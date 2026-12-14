"""Replay a named mathematical contract in an isolated working directory."""
import argparse
import concurrent.futures
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import platform

HERE = Path(__file__).resolve().parent
TIERS = ("smoke", "certificate", "full")

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def preflight():
    if sys.version_info[:2] != (3, 12):
        raise RuntimeError("Use CPython 3.12 with the pinned wheels.")
    if sys.flags.optimize:
        raise RuntimeError("Checks use Python assertions. Disable optimized mode.")
    versions = {}
    for line in (HERE.parent / "requirements.txt").read_text().splitlines():
        name, required = line.split("==")
        versions[name] = importlib.metadata.version(name)
        if versions[name] != required:
            raise RuntimeError(f"{name}: expected {required}, found {versions[name]}")
    import flint
    if flint.__FLINT_VERSION__ != "3.6.0":
        raise RuntimeError(f"Expected native FLINT 3.6.0, found {flint.__FLINT_VERSION__}")
    ctx = flint.fq_default_ctx(13, 4)
    if ctx.gen() ** (13 ** 4) != ctx.gen():
        raise RuntimeError("Extension-field arithmetic failed.")
    versions.update(python=sys.version.split()[0], FLINT=flint.__FLINT_VERSION__)
    return versions

def execute(job, inputs, output, timeout):
    started = time.monotonic()
    key = job["id"]
    record = {"id": key, "tier": job["cost"], "stages": [], "status": "failed"}
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", PYTHONHASHSEED="0",
               PATH=str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"])
    for k in ("PYTHONOPTIMIZE", "PYTHONPATH", "PRIMARY", "PAIR", "PRIOR"):
        env.pop(k, None)
    try:
        directory = HERE / job["directory"]
        files = inputs[job["directory"]]
        group_digest = hashlib.sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        if group_digest != job["input_group_sha256"]:
            raise ValueError("Input list differs from registry contract")
        record["input_group_sha256"] = group_digest
        record["target"] = job["target"]
        if not files:
            raise RuntimeError("Empty input manifest")
        with tempfile.TemporaryDirectory(prefix="ericksen-") as tmp:
            temp = Path(tmp) / "model"
            temp.mkdir()
            for rel, sha in files.items():
                target = temp / rel
                target.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(directory / rel, target)
                if digest(target) != sha:
                    raise ValueError(f"SHA256 mismatch: {rel}")
            for tool in job.get("native_tools", []):
                if not shutil.which(tool, path=env["PATH"]):
                    raise FileNotFoundError(tool)
            if not job["stages"]:
                raise ValueError("No stage registered")
            for index, stage in enumerate(job["stages"], 1):
                if stage[0] == "sh":
                    entry = stage[1]
                    argv = stage
                else:
                    entry = stage[0]
                    argv = [sys.executable, "-u", *stage]
                if entry not in files or not (temp / entry).is_file():
                    raise FileNotFoundError(entry)
                path = output / f"{key}.{index}.txt"
                t = time.monotonic()
                with path.open("wb") as stream:
                    proc = subprocess.run(argv, cwd=temp, env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=timeout or None)
                stage_result = {"arguments": stage, "returncode": proc.returncode,
                                "seconds": round(time.monotonic() - t, 3),
                                "stdout_sha256": digest(path), "log": path.name}
                record["stages"].append(stage_result)
                if proc.returncode:
                    raise RuntimeError(f"{entry} exited {proc.returncode}")
                intermediate = job.get("intermediate_stdout", {}).get(stage[0])
                if intermediate:
                    shutil.copyfile(path, temp / intermediate)
                observed = path.read_text(errors="replace")
                for marker in job.get("required_output", {}).get(str(index), []):
                    if marker not in observed:
                        raise RuntimeError(f"{entry} did not report {marker!r}")
            record["status"] = "passed"
    except Exception as err:
        record["error"] = str(err)
    record["seconds"] = round(time.monotonic() - started, 3)
    print(f"{key}: {record['status']} ({record['seconds']} s)", flush=True)
    return record

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--list", action="store_true")
    group.add_argument("--smoke", action="store_const", dest="tier", const=0)
    group.add_argument("--certificates", action="store_const", dest="tier", const=1)
    group.add_argument("--full", action="store_const", dest="tier", const=2)
    group.add_argument("--only", metavar="ID")
    parser.add_argument("--report", type=Path, default=Path("verification-output"))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=0, help="timeout in seconds per stage (default unlimited)")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 0:
        parser.error("invalid job count or timeout")
    jobs = json.loads((HERE / "registry.json").read_text())["jobs"]
    if args.list:
        for j in jobs:
            print(f"{j['id']:35} {j['cost']:12} {j['target']}")
        return 0
    if args.only:
        chosen = [j for j in jobs if args.only in [j["id"], *j["legacy_aliases"]]]
    else:
        chosen = [j for j in jobs if TIERS.index(j["cost"]) <= args.tier]
    if not chosen:
        parser.error("no matching verification job")
    args.report.mkdir(parents=True, exist_ok=True)
    report = {"command": sys.argv[1:], "jobs": [], "requested": [j["id"] for j in chosen]}
    t = time.monotonic()
    try:
        report["environment"] = preflight()
        inputs = json.loads((HERE / "inputs.json").read_text())
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            futures = [pool.submit(execute, j, inputs, args.report, args.timeout) for j in chosen]
            report["jobs"] = [f.result() for f in futures]
    except Exception as err:
        report["preflight_or_runner_error"] = str(err)
    for result in report["jobs"]:
        result["environment"] = report["environment"]
        result["exit_code"] = 0 if result["status"] == "passed" else 1
        (args.report/(result["id"] + ".json")).write_text(json.dumps(result,indent=2)+"\n")
    report["passed"] = len(report["jobs"]) == len(chosen) and all(x["status"] == "passed" for x in report["jobs"])
    report["seconds"] = round(time.monotonic() - t, 3)
    (args.report / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["passed"] else 1

if __name__ == "__main__":
    raise SystemExit(main())
