// Checks each file a pull request adds or changes under templates/ against
// the author's repository it names: the tag points to the commit, and
// photon.jsonc at that commit is a template Photon can list and a reviewer
// can trust to run what the commit holds.
//
// It reads the pull request and the author's repository only as data, through
// GitHub's API and git ls-remote, and never runs code from either.

import { execFile } from "node:child_process";
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import { posix } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";
import { readTemplate } from "@photon-ai/template";
import templatePackage from "@photon-ai/template/package.json" with {
  type: "json",
};
import { parse } from "jsonc-parser";

const run = promisify(execFile);

const ORGANIZATION = "photon-comm";
const ENTRY_FILE = /^templates\/([a-z0-9]+(?:-[a-z0-9]+)*)\.json$/;
const REPOSITORY =
  /^https:\/\/github\.com\/([A-Za-z0-9][A-Za-z0-9-]{0,38})\/([A-Za-z0-9._-]{1,100})$/;
const TAG = /^(?!.*\.\.)[A-Za-z0-9][A-Za-z0-9._/+-]{0,127}$/;
const COMMIT = /^[0-9a-f]{40}$/;
const PINNED = /@sha256:[0-9a-f]{64}$/;
const VERSION = /^(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?$/;

/** Lockfiles a build installs from, so one commit always installs the same dependencies. */
const LOCKFILES = new Set([
  "package-lock.json",
  "npm-shrinkwrap.json",
  "pnpm-lock.yaml",
  "yarn.lock",
  "bun.lock",
  "bun.lockb",
  "deno.lock",
  "uv.lock",
  "poetry.lock",
  "Pipfile.lock",
  "pdm.lock",
  "Cargo.lock",
  "go.sum",
  "Gemfile.lock",
  "composer.lock",
  "mix.lock",
]);

const pass = (text) => ({ ok: true, text });
const fail = (text) => ({ ok: false, text });
const note = (text) => ({ ok: null, text });

const github = async (path, accept = "application/vnd.github+json") => {
  const token = process.env.GITHUB_TOKEN;
  const response = await fetch(`https://api.github.com${path}`, {
    headers: {
      Accept: accept,
      ...(token ? { Authorization: `Bearer ${token}` } : {}),
      "User-Agent": "photon-template-registry",
      "X-GitHub-Api-Version": "2022-11-28",
    },
    signal: AbortSignal.timeout(30_000),
  });
  if (response.status === 404) {
    return null;
  }
  if (!response.ok) {
    throw new Error(`GitHub answered ${response.status} for ${path}`);
  }
  return accept.endsWith(".raw") ? response.text() : response.json();
};

const contents = (repository, path, ref) =>
  github(
    `/repos/${repository}/contents/${path.split("/").map(encodeURIComponent).join("/")}?ref=${encodeURIComponent(ref)}`,
    "application/vnd.github.raw"
  );

/** The commit a tag points to, or null when the repository has no such tag. */
const tagCommit = async (repository, tag) => {
  const ref = `refs/tags/${tag}`;
  // No stored credentials, so a repository only counts when it's public.
  const { stdout } = await run(
    "git",
    [
      "-c",
      "credential.helper=",
      "ls-remote",
      `https://github.com/${repository}.git`,
      ref,
      `${ref}^{}`,
    ],
    { env: { ...process.env, GIT_TERMINAL_PROMPT: "0" }, timeout: 60_000 }
  );
  const refs = new Map(
    stdout
      .split("\n")
      .filter(Boolean)
      .map((line) => line.split("\t").reverse())
  );
  // An annotated tag points to a tag object; ^{} is the commit under it.
  return refs.get(`${ref}^{}`) ?? refs.get(ref) ?? null;
};

/** Every file and directory at a commit, or null when GitHub can't list them all. */
const treeAt = async (repository, commit) => {
  const tree = await github(
    `/repos/${repository}/git/trees/${commit}?recursive=1`
  );
  if (!tree || tree.truncated) {
    return null;
  }
  const files = new Set();
  const directories = new Set();
  for (const item of tree.tree) {
    if (item.type === "blob") {
      files.add(item.path);
    } else if (item.type === "tree") {
      directories.add(item.path);
    }
  }
  return { directories, files };
};

/** A path photon.jsonc gives, such as "./apps/web", as a path from the root. */
const fromRoot = (path) => {
  const normalized = posix
    .normalize(path)
    .replace(/^(\.\/)+/, "")
    .replace(/\/+$/, "");
  return normalized === "" ? "." : normalized;
};

const isUnder = (path, directory) =>
  directory === "." || path === directory || path.startsWith(`${directory}/`);

const parseVersion = (version) => {
  const match = VERSION.exec(version);
  return {
    core: match.slice(1, 4).map(BigInt),
    pre: match[4] ? match[4].split(".") : [],
  };
};

/** Semver precedence: negative when a comes first, positive when b does. */
const compareVersions = (a, b) => {
  const x = parseVersion(a);
  const y = parseVersion(b);
  for (let i = 0; i < 3; i += 1) {
    if (x.core[i] !== y.core[i]) {
      return x.core[i] < y.core[i] ? -1 : 1;
    }
  }
  // A pre-release comes before its release.
  if (x.pre.length === 0 || y.pre.length === 0) {
    return y.pre.length - x.pre.length;
  }
  for (let i = 0; i < Math.max(x.pre.length, y.pre.length); i += 1) {
    const [p, q] = [x.pre[i], y.pre[i]];
    if (p === undefined || q === undefined) {
      return p === undefined ? -1 : 1;
    }
    if (p !== q) {
      const [pn, qn] = [/^\d+$/.test(p), /^\d+$/.test(q)];
      if (pn && qn) {
        return BigInt(p) < BigInt(q) ? -1 : 1;
      }
      if (pn !== qn) {
        return pn ? -1 : 1;
      }
      return p < q ? -1 : 1;
    }
  }
  return 0;
};

/** Each image a Dockerfile builds FROM without pinning it by digest. */
const unpinnedImages = (dockerfile) => {
  const stages = new Set();
  const unpinned = [];
  for (const line of dockerfile.replace(/\\\r?\n/g, " ").split(/\r?\n/)) {
    const words = line.trim().split(/\s+/);
    if (words[0]?.toUpperCase() !== "FROM") {
      continue;
    }
    const [image, as, stage] = words
      .slice(1)
      .filter((word) => !word.startsWith("--"));
    // scratch and earlier stages aren't pulled from anywhere.
    const pulled =
      image &&
      image.toLowerCase() !== "scratch" &&
      !stages.has(image.toLowerCase());
    if (pulled && !PINNED.test(image)) {
      unpinned.push(image);
    }
    if (as?.toUpperCase() === "AS" && stage) {
      stages.add(stage.toLowerCase());
    }
  }
  return unpinned;
};

/**
 * The version a listed photon.jsonc gives. It was read with the rules of its
 * day, which today's may not take, so only its version is read.
 */
const listedVersion = (text) => {
  const version = parse(text ?? "", [], { allowTrailingComma: true })?.version;
  return typeof version === "string" && VERSION.test(version) ? version : null;
};

const sameRepository = (a, b) => {
  const plain = (url) =>
    url.trim().toLowerCase().replace(/\/+$/, "").replace(/\.git$/, "");
  return plain(a) === plain(b);
};

let organizationNames;

/** The name each public template in photon-comm has, mapped to its repository. */
const takenNames = async () => {
  if (!organizationNames) {
    organizationNames = new Map();
    for (let page = 1; ; page += 1) {
      const repositories = await github(
        `/orgs/${ORGANIZATION}/repos?type=public&per_page=100&page=${page}`
      );
      for (const repository of repositories) {
        if (repository.archived) {
          continue;
        }
        const text = await contents(
          repository.full_name,
          "photon.jsonc",
          repository.default_branch
        );
        if (text === null) {
          continue;
        }
        const read = readTemplate(text);
        const name = read.status === "listed" ? read.manifest.name : read.name;
        if (name) {
          organizationNames.set(name, repository.full_name);
        }
      }
      if (repositories.length < 100) {
        return organizationNames;
      }
    }
  }
  return organizationNames;
};

/** A registry file's fields, or why it isn't one. */
const parseEntry = (text) => {
  let entry;
  try {
    entry = JSON.parse(text);
  } catch (error) {
    return { error: `It isn't JSON: ${error.message}` };
  }
  const keys =
    entry && typeof entry === "object" && !Array.isArray(entry)
      ? Object.keys(entry).sort().join()
      : "";
  if (keys !== "commit,repository,tag") {
    return {
      error:
        'It has to be an object with exactly "repository", "tag" and "commit".',
    };
  }
  const { commit, repository, tag } = entry;
  if (
    typeof repository !== "string" ||
    !REPOSITORY.test(repository) ||
    repository.endsWith(".git")
  ) {
    return {
      error:
        '"repository" has to be a GitHub repository URL, such as https://github.com/alice/weather-agent.',
    };
  }
  if (typeof tag !== "string" || !TAG.test(tag)) {
    return { error: '"tag" has to be the name of a tag, such as v1.3.0.' };
  }
  if (typeof commit !== "string" || !COMMIT.test(commit)) {
    return { error: '"commit" has to be a full 40-character commit SHA.' };
  }
  const [, owner, name] = REPOSITORY.exec(repository);
  return { commit, repository, slug: `${owner}/${name}`, tag };
};

/**
 * Checks one template at the commit its registry file names, once the tag is
 * known to point there. `previous` is its entry on main, if it has one, and
 * `newName` says whether the name is new to the registry.
 */
export const checkCommit = async ({ entry, name, newName, previous }) => {
  const results = [];
  const tree = await treeAt(entry.slug, entry.commit);
  if (!tree) {
    return [fail(`GitHub can't list every file at ${entry.commit}.`)];
  }
  if (!tree.files.has("photon.jsonc")) {
    return [fail("The repository has no photon.jsonc at its root.")];
  }
  const inRepository = (path) => {
    const relative = fromRoot(path);
    return (
      relative === "." ||
      tree.files.has(relative) ||
      tree.directories.has(relative)
    );
  };

  const read = readTemplate(
    (await contents(entry.slug, "photon.jsonc", entry.commit)) ?? "",
    { fileExists: inRepository }
  );
  if (read.status !== "listed") {
    const why =
      read.status === "needs_newer_photon"
        ? [read.message]
        : read.errors;
    return [
      fail(
        `photon.jsonc doesn't pass @photon-ai/template ${templatePackage.version}: ${why.join(" ")}`
      ),
    ];
  }
  const manifest = read.manifest;
  results.push(
    pass(`photon.jsonc passes @photon-ai/template ${templatePackage.version}.`)
  );

  results.push(
    manifest.name === name
      ? pass(`The template is named ${name}, like its file.`)
      : fail(
          `photon.jsonc names the template ${manifest.name}, but its file is templates/${name}.json.`
        )
  );
  if (newName) {
    const taken = (await takenNames()).get(manifest.name);
    results.push(
      taken
        ? fail(`The name ${manifest.name} is taken by ${taken}.`)
        : pass(`The name ${manifest.name} isn't taken in ${ORGANIZATION}.`)
    );
  }

  if (previous) {
    if (!sameRepository(previous.repository, entry.repository)) {
      results.push(
        note(
          `The repository changes from ${previous.repository} to ${entry.repository}.`
        )
      );
    }
    const listed = listedVersion(
      await contents(previous.slug, "photon.jsonc", previous.commit)
    );
    if (listed) {
      results.push(
        compareVersions(manifest.version, listed) > 0
          ? pass(`Version ${manifest.version} is higher than the listed ${listed}.`)
          : fail(`Version ${manifest.version} has to be higher than the listed ${listed}.`)
      );
    } else {
      results.push(
        fail(
          `The listed photon.jsonc at ${previous.commit} has no version to compare with.`
        )
      );
    }
  }

  const { railway, vercel } = manifest.hosts;
  if (railway?.build.type === "image") {
    results.push(
      fail(
        `Railway runs the image ${railway.build.image} instead of building the repository; use a Dockerfile build, so what runs is the reviewed code.`
      )
    );
  } else if (railway) {
    // Railway reads only the root directory, and the Dockerfile path from it.
    const root = fromRoot(railway.rootDirectory);
    const dockerfile = fromRoot(
      posix.join(root, railway.build.path.replace(/^\/+/, ""))
    );
    if (tree.files.has(dockerfile)) {
      const unpinned = unpinnedImages(
        (await contents(entry.slug, dockerfile, entry.commit)) ?? ""
      );
      results.push(
        unpinned.length === 0
          ? pass(`Railway builds ${dockerfile}, and every FROM in it is pinned by digest.`)
          : fail(
              `${dockerfile} builds FROM ${unpinned.join(", ")} without a digest; pin each, such as node:24@sha256:<digest>.`
            )
      );
    } else {
      results.push(fail(`Railway builds ${dockerfile}, which isn't in the repository.`));
    }
  }

  const lockfiles = [...tree.files].filter((path) =>
    LOCKFILES.has(posix.basename(path))
  );
  const roots = [];
  if (railway) {
    // Railway pulls only its root directory, so the lockfile has to be in it.
    const root = fromRoot(railway.rootDirectory);
    roots.push({
      found: lockfiles.some((path) => isUnder(path, root)),
      where: root === "." ? "the repository" : root,
    });
  }
  if (vercel) {
    // Vercel also installs from a workspace's lockfile above the root directory.
    const root = fromRoot(vercel.rootDirectory);
    roots.push({
      found: lockfiles.some((path) => isUnder(root, posix.dirname(path))),
      where: root === "." ? "the repository's root" : `${root} or above it`,
    });
  }
  if (roots.length === 0) {
    roots.push({ found: lockfiles.length > 0, where: "the repository" });
  }
  for (const { found, where } of roots) {
    results.push(
      found
        ? pass(`There's a lockfile in ${where}.`)
        : fail(
            `There's no lockfile in ${where}, such as ${[...LOCKFILES].slice(0, 4).join(", ")}.`
          )
    );
  }

  const { guide } = manifest.selfRun;
  if (guide?.startsWith("https://")) {
    results.push(
      fail(
        `selfRun.guide links to ${guide}; it has to be a file in the repository, so it's part of what's reviewed.`
      )
    );
  } else if (guide) {
    const file = fromRoot(guide.replace(/#.*$/, ""));
    results.push(
      tree.files.has(file)
        ? pass(`selfRun.guide is ${guide}, in the repository.`)
        : fail(`selfRun.guide is ${guide}, which isn't in the repository.`)
    );
  }

  const source = manifest.links.source;
  if (!source) {
    results.push(fail(`photon.jsonc has no links.source; set it to ${entry.repository}.`));
  } else {
    results.push(
      sameRepository(source, entry.repository)
        ? pass(`links.source is ${entry.repository}.`)
        : fail(`links.source is ${source}, not ${entry.repository}.`)
    );
  }
  return results;
};

/**
 * Checks one registry file a pull request adds or changes. `previousText` is
 * the entry it replaces on main, if any, and `newName` says whether the
 * template's name is new to the registry.
 */
export const checkEntry = async ({ name, newName, previousText, text }) => {
  const entry = parseEntry(text);
  if (entry.error) {
    return { results: [fail(entry.error)] };
  }
  const listed = previousText === null ? null : parseEntry(previousText);
  const previous = listed?.error ? null : listed;

  let tagged;
  try {
    tagged = await tagCommit(entry.slug, entry.tag);
  } catch {
    return {
      results: [fail(`${entry.repository} can't be read; it has to be a public repository.`)],
    };
  }
  if (tagged !== entry.commit) {
    return {
      results: [
        fail(
          tagged
            ? `Tag ${entry.tag} points to ${tagged}, not ${entry.commit}.`
            : `${entry.repository} has no tag ${entry.tag}.`
        ),
        note("The other checks run once the tag points to the commit."),
      ],
    };
  }

  const results = [pass(`Tag ${entry.tag} points to ${entry.commit}.`)];
  results.push(...(await checkCommit({ entry, name, newName, previous })));
  const review =
    previous && sameRepository(previous.repository, entry.repository)
      ? `https://github.com/${entry.slug}/compare/${previous.commit}...${entry.commit}`
      : `https://github.com/${entry.slug}/tree/${entry.commit}`;
  return { results, review };
};

const pullRequestFiles = async (repository, number) => {
  const files = [];
  for (let page = 1; ; page += 1) {
    const batch = await github(
      `/repos/${repository}/pulls/${number}/files?per_page=100&page=${page}`
    );
    files.push(...batch);
    if (batch.length < 100) {
      return files;
    }
  }
};

/** GitHub's workflow commands escape these in a message and a property. */
const escapeData = (value) =>
  value.replace(/%/g, "%25").replace(/\r/g, "%0D").replace(/\n/g, "%0A");
const escapeProperty = (value) =>
  escapeData(value).replace(/:/g, "%3A").replace(/,/g, "%2C");

const main = async () => {
  const repository = process.env.GITHUB_REPOSITORY;
  const head = process.env.HEAD_SHA;
  const files = await pullRequestFiles(repository, process.env.PULL_REQUEST);

  const reports = [];
  const outside = [];
  for (const file of files) {
    const path = file.filename;
    if (!path.startsWith("templates/")) {
      outside.push(path);
      continue;
    }
    if (file.status === "removed") {
      reports.push({ path, results: [note("Removed: the template leaves the registry.")] });
      continue;
    }
    const match = ENTRY_FILE.exec(path);
    if (!match) {
      reports.push({
        path,
        results: [fail("templates/ holds one <name>.json per template, named after it.")],
      });
      continue;
    }
    // main, checked out here, holds the entry as it's listed now.
    const before = file.status === "renamed" ? file.previous_filename : path;
    const previousText =
      ENTRY_FILE.test(before) && existsSync(before)
        ? readFileSync(before, "utf8")
        : null;
    try {
      const text = await contents(repository, path, head);
      reports.push({
        path,
        ...(await checkEntry({
          name: match[1],
          newName: previousText === null || before !== path,
          previousText,
          text,
        })),
      });
    } catch (error) {
      reports.push({ path, results: [fail(`The check couldn't finish: ${error.message}`)] });
    }
  }

  const lines = ["# Registry check", ""];
  if (outside.length > 0) {
    lines.push(
      `This pull request also changes files outside templates/: ${outside.map((path) => `\`${path}\``).join(", ")}.`,
      ""
    );
  }
  if (reports.length === 0) {
    lines.push("No file under templates/ changes.");
  }
  let failed = false;
  for (const { path, results, review } of reports) {
    lines.push(`## ${path}`, "");
    for (const { ok, text } of results) {
      lines.push(`- ${ok === true ? "✅" : ok === false ? "❌" : "ℹ️"} ${text}`);
      if (ok === false) {
        failed = true;
        console.log(
          `::error file=${escapeProperty(path)},title=Registry check::${escapeData(text)}`
        );
      }
    }
    if (review) {
      lines.push("", `Review the code: ${review}`);
    }
    lines.push("");
  }
  const summary = lines.join("\n");
  console.log(summary);
  if (process.env.GITHUB_STEP_SUMMARY) {
    appendFileSync(process.env.GITHUB_STEP_SUMMARY, `${summary}\n`);
  }
  if (failed) {
    process.exitCode = 1;
  }
};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  await main();
}
