import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { appendFileSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import os from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const repository = fileURLToPath(new URL("../../", import.meta.url));
const cliWarmup = 3;
const cliRuns = 31;
const suites = {
  small: {
    title: "Small workloads (per-operation batch averages)",
    args: ["bench", "--iterations", "20000", "--warmup", "2", "--runs", "21"],
  },
  agda: {
    title: "In-process Agda stages (per-operation batch averages)",
    args: ["bench-agda", "--iterations", "64", "--warmup", "2", "--runs", "21"],
  },
  edits: {
    title: "Individual document edits",
    args: ["bench-agda", "agda_edit", "--iterations", "1", "--warmup", "3", "--runs", "31"],
  },
};

function run(executable, args, options = {}) {
  const result = spawnSync(executable, args, { encoding: "utf8", ...options });
  if (result.error) throw result.error;
  if (result.status !== 0) {
    throw new Error(`${executable} exited with ${result.status ?? result.signal}: ${result.stderr.trim()}`);
  }
  return result;
}

function checkOutput(output, { path, declarations }) {
  const expected = `checked ${path} (${declarations} definitions)`;
  if (output.trim() !== expected) {
    throw new Error(`expected ${JSON.stringify(expected)}, got ${JSON.stringify(output.trim())}`);
  }
}

function measureCli(agx, fixture) {
  const args = ["check", fixture.path];
  const started = process.hrtime.bigint();
  const direct = run(agx, args);
  const wallNs = Number(process.hrtime.bigint() - started);
  checkOutput(direct.stdout, fixture);
  if (direct.stderr.trim()) throw new Error(direct.stderr.trim());

  // A separate invocation keeps the resource sampler out of the wall measurement.
  const mac = process.platform === "darwin";
  const timeArgs = mac ? ["-lp"] : ["-f", "%U,%S,%M"];
  const resources = run("/usr/bin/time", [...timeArgs, agx, ...args], {
    env: { ...process.env, LC_ALL: "C" },
  });
  checkOutput(resources.stdout, fixture);
  const memory = mac
    ? resources.stderr.match(/^\s*(\d+)\s+maximum resident set size\s*$/m)?.[1]
    : resources.stderr.trim().match(/^\d+\.\d+,\d+\.\d+,(\d+)$/)?.[1];
  const user = mac ? resources.stderr.match(/^user (\d+\.\d+)$/m)?.[1] : resources.stderr.split(",")[0];
  const system = mac ? resources.stderr.match(/^sys (\d+\.\d+)$/m)?.[1] : resources.stderr.split(",")[1];
  if (memory === undefined || user === undefined || system === undefined || Number(memory) <= 0) {
    throw new Error(`missing process resource usage: ${resources.stderr.trim()}`);
  }
  return [wallNs, Math.round((Number(user) + Number(system)) * 1e9), Number(memory) * (mac ? 1 : 1024)];
}

function sampleCli(agx, fixtures) {
  const lines = ["workload,sample,wall_ns,cpu_ns,peak_rss_bytes,exit_code,declarations"];
  for (let sample = 1 - cliWarmup; sample <= cliRuns; sample++) {
    for (const [name, fixture] of Object.entries(fixtures)) {
      const measurements = measureCli(agx, fixture);
      if (sample > 0) lines.push([name, sample, ...measurements, 0, fixture.declarations].join(","));
    }
  }
  return lines.join("\n") + "\n";
}

function median(values) {
  const sorted = values.toSorted((left, right) => left - right);
  return (sorted[Math.floor((sorted.length - 1) / 2)] + sorted[Math.floor(sorted.length / 2)]) / 2;
}

function csvRows(csv) {
  const [header, ...rows] = csv.trim().split("\n");
  const columns = header.split(",");
  return rows.map((line) => {
    const values = line.split(",");
    return Object.fromEntries(columns.map((key, index) => [key, values[index]]));
  });
}

function summarize(title, csv, cli = false) {
  const groups = new Map();
  for (const row of csvRows(csv)) {
    const iterations = cli ? 1 : Number(row.iterations);
    const memory = Number(cli ? row.peak_rss_bytes : row.bytes_per_op);
    const wall = Number(row.wall_ns) / iterations / 1e6;
    const cpu = Number(row.cpu_ns) / iterations / 1e6;
    if (!row.workload || wall <= 0 || ![wall, cpu, memory].every(Number.isFinite)) {
      throw new Error(`invalid sample in ${title}: ${JSON.stringify(row)}`);
    }
    if (!groups.has(row.workload)) groups.set(row.workload, []);
    groups.get(row.workload).push({ wall, cpu, memory });
  }
  if (groups.size === 0) throw new Error(`no samples in ${title}`);
  const lines = [
    `### ${title}\n`,
    "| Workload | Samples | Wall p50 (ms) | Wall p95 (ms) | CPU p50 (ms) | Memory p50 |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
  ];
  for (const [workload, samples] of groups) {
    const wall = samples.map((sample) => sample.wall).toSorted((left, right) => left - right);
    const p95 = wall[Math.ceil(wall.length * 0.95) - 1];
    const cpu = median(samples.map((sample) => sample.cpu));
    const memory = median(samples.map((sample) => sample.memory));
    const unit = cli ? "B RSS" : "B allocated/op";
    lines.push(`| \`${workload}\` | ${samples.length} | ${median(wall).toFixed(6)} | ${p95.toFixed(6)} | ${cpu.toFixed(6)} | ${memory.toFixed(2)} ${unit} |`);
  }
  return lines.join("\n");
}

function summarizeLsp(csv) {
  const groups = new Map();
  for (const row of csvRows(csv)) {
    const wall = Number(row.wall_ns) / 1e6;
    const request = Number(row.request_bytes);
    const response = Number(row.response_bytes);
    if (!row.workload || ![wall, request, response].every((n) => Number.isFinite(n) && n > 0)) {
      throw new Error(`invalid LSP sample: ${JSON.stringify(row)}`);
    }
    if (!groups.has(row.workload)) groups.set(row.workload, []);
    groups.get(row.workload).push({ wall, request, response });
  }
  if (groups.size === 0) throw new Error("no LSP samples");
  const lines = [
    "### Language-server I/O\n",
    "| Workload | Samples | Wall p50 (ms) | Wall p95 (ms) | Request p50 (B) | Response p50 (B) |",
    "| --- | ---: | ---: | ---: | ---: | ---: |",
  ];
  for (const [workload, samples] of groups) {
    const wall = samples.map((sample) => sample.wall).toSorted((a, b) => a - b);
    const p95 = wall[Math.ceil(wall.length * 0.95) - 1];
    lines.push(`| \`${workload}\` | ${samples.length} | ${median(wall).toFixed(6)} | ${p95.toFixed(6)} | ${median(samples.map((sample) => sample.request))} | ${median(samples.map((sample) => sample.response))} |`);
  }
  return lines.join("\n");
}

function sha256(content) {
  return createHash("sha256").update(content).digest("hex");
}

function collect(agx, performance, output) {
  if (process.platform !== "darwin" && process.platform !== "linux") {
    throw new Error("benchmark collection supports Linux and macOS");
  }
  const suite = process.env.AGX_BENCH_SUITE ?? "all";
  if (!["all", "general", "lsp"].includes(suite)) {
    throw new Error("AGX_BENCH_SUITE must be all, general, or lsp");
  }
  const generalSuites = suite !== "lsp" ? Object.entries(suites) : [];
  const lspArguments = suite !== "general"
    ? ["bench-lsp", agx, "--runs", "31", "--warmup", "5"]
    : null;
  const revision = run("git", ["rev-parse", "HEAD"], { cwd: repository }).stdout.trim();
  const dirty = Boolean(run("git", ["status", "--porcelain"], { cwd: repository }).stdout.trim());
  const started = new Date().toISOString();
  mkdirSync(output, { recursive: true });
  const directory = mkdtempSync(join(output, `${started.replace(/[:.]/g, "")}-${revision.slice(0, 12)}-`));
  const metadata = {
    schema: 1,
    suite,
    revision,
    dirty,
    started_utc: started,
    platform: `${os.type()} ${os.release()}`,
    architecture: os.arch(),
    cpu_model: os.cpus().at(0)?.model,
    logical_cpus: os.cpus().length,
    runner_label: process.env.AGX_BENCH_RUNNER,
    node: process.versions.node,
    oxcaml: run(join(repository, "_opam/bin/ocamlopt"), ["-version"]).stdout.trim(),
    dune: run(join(repository, "_opam/bin/dune"), ["--version"]).stdout.trim(),
    build_profile: "release",
    binary_sha256: { agx: sha256(readFileSync(agx)), performance: sha256(readFileSync(performance)) },
    ocamlrunparam: process.env.OCAMLRUNPARAM,
    camlrunparam: process.env.CAMLRUNPARAM,
    suite_arguments: {
      ...Object.fromEntries(generalSuites.map(([name, suite]) => [name, suite.args])),
      ...(lspArguments ? { lsp_io: lspArguments } : {}),
    },
  };
  const fixtures = {};
  if (generalSuites.length > 0) {
    const generated = join(directory, "dependent128.agda");
    writeFileSync(generated, run(performance, ["fixture"]).stdout);
    fixtures.cli_identity = { path: join(repository, ".x/fixtures/owned/identity.agda"), declarations: 2 };
    fixtures.cli_dependent_128 = { path: generated, declarations: 128 };
    Object.assign(metadata, {
      cli_warmup: cliWarmup,
      cli_runs: cliRuns,
      cli_cpu_resolution_ns: 10_000_000,
      cli_resource_sample: "separate process paired with each direct wall sample",
      edited_fixture_sha256: sha256(run(performance, ["fixture", "edited"]).stdout),
      fixtures: Object.fromEntries(Object.entries(fixtures).map(([name, fixture]) => {
        const bytes = readFileSync(fixture.path);
        return [name, { bytes: bytes.length, sha256: sha256(bytes), declarations: fixture.declarations }];
      })),
    });
  }
  writeFileSync(join(directory, "metadata.json"), JSON.stringify(metadata, null, 2) + "\n");
  const sections = [
    `## Ag2O benchmarks for \`${revision.slice(0, 12)}\` (${os.arch()}, release)`,
  ];
  if (generalSuites.length > 0) {
    const cli = sampleCli(agx, fixtures);
    writeFileSync(join(directory, "cli.csv"), cli);
    sections.push(summarize("Fresh CLI processes after file warmup", cli, true));
  }
  for (const [name, suite] of generalSuites) {
    const csv = run(performance, suite.args).stdout;
    writeFileSync(join(directory, `${name}.csv`), csv);
    sections.push(summarize(suite.title, csv));
  }
  if (lspArguments) {
    const lsp = run(performance, lspArguments).stdout;
    writeFileSync(join(directory, "lsp_io.csv"), lsp);
    sections.push(summarizeLsp(lsp));
  }
  const report = sections.join("\n\n") + "\n";
  writeFileSync(join(directory, "summary.md"), report);
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, report);
  console.log(directory);
}

const args = process.argv.slice(2);
try {
  if (args.length !== 3) throw new Error("usage: node .x/bench/collect.mjs AG2O PERFORMANCE OUTPUT");
  collect(...args.map((path) => resolve(path)));
} catch (error) {
  console.error(`benchmark: ${error.message}`);
  process.exitCode = 1;
}
