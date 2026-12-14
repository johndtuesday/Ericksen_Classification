"""Verify the shipped replay records, their exact input groups and Lean source hashes."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
verification = root / "verification"

def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))

def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def check(report_dir):
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    jobs = read_json(verification / "registry.json")["jobs"]
    inputs = read_json(verification / "inputs.json")
    report = read_json(report_dir / "report.json")
    assert report["passed"] and report["requested"] == [job["id"] for job in jobs]
    assert len(jobs) == len(set(report["requested"])) == len(report["jobs"])
    assert inputs.keys() == {job["directory"] for job in jobs}
    assert {p.name for p in (verification / "checks").iterdir() if p.is_dir()} == {
        Path(directory).parts[1] for directory in inputs}
    with (verification / "release/retired-jobs.tsv").open() as stream:
        retired = list(csv.DictReader(stream, delimiter="\t"))
    active_ids = set(report["requested"])
    for row in retired:
        assert row["id"] not in active_ids and not (verification / row["directory"]).exists()
    for directory, files in inputs.items():
        folder = verification / directory
        shipped = {f.relative_to(folder).as_posix() for f in folder.rglob("*")
                   if f.is_file() and "__pycache__" not in f.parts}
        assert files.keys() == shipped, directory
        for name, expected in files.items():
            assert file_hash(folder / name) == expected, (directory, name)
    for job, summary in zip(jobs, report["jobs"], strict=True):
        key = job["id"]
        assert summary == read_json(report_dir / f"{key}.json"), key
        record = summary
        group = inputs[job["directory"]]
        digest = hashlib.sha256(json.dumps(group, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        assert record["status"] == "passed" and record["exit_code"] == 0 and record["id"] == key
        assert record["input_group_sha256"] == job["input_group_sha256"] == digest, key
        assert record["target"] == job["target"] and record["tier"] == job["cost"]
        assert [stage["arguments"] for stage in record["stages"]] == job["stages"], key
        for i, stage in enumerate(record["stages"], 1):
            path = report_dir / f"{key}.{i}.txt"
            assert stage["log"] == path.name and stage["returncode"] == 0, key
            assert file_hash(path) == stage["stdout_sha256"], path
            for marker in job.get("required_output", {}).get(str(i), []):
                assert marker in path.read_text(), (key, marker)

    lean = root / "lean"
    with (lean / "evidence/module-build.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    sources = {lean / row["source"] for row in rows}
    assert len(rows) == len(sources) and sources == {*((lean / "Ericksen").glob("*.lean")), lean / "Ericksen.lean"}
    for row in rows:
        assert file_hash(lean / row["source"]) == row["sha256"], row["source"]
    print(f"Verified {len(jobs)} contracts, {len(inputs)} input groups, all stage logs and {len(rows)} Lean source hashes.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=verification / "runs/full")
    check(parser.parse_args().report)
