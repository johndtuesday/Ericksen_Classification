"""Reproduce a migrated member from an original member or normalized reference directory."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
def sha(data): return hashlib.sha256(data).hexdigest()

def convert(member, original):
    with (HERE/"members.tsv").open(newline="") as file:
        records={r["public_path"]:r for r in csv.DictReader(file,delimiter="\t")}
    row=records[member]
    mode=row["migration"]
    if mode=="new":
        raise ValueError("This internal check was authored for the repository.")
    if mode=="normalize-reference-outputs":
        expected=json.loads((HERE/"normal-section-source-digests.json").read_text())
        result={}
        for name, digest in expected.items():
            raw=(original/name).read_bytes()
            if sha(raw)!=digest: raise ValueError(f"Original digest differs: {name}")
            lines=[s.strip() for s in raw.decode().splitlines() if s.strip() and not s.startswith("linear section ")]
            result[Path(name).stem]=sha("\n".join(lines).encode())
        data=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    else:
        data=original.read_bytes()
        if sha(data)!=row["original_sha256"]:raise ValueError("Original input digest differs.")
        if mode=="source patch":
            lines=data.decode().splitlines(keepends=True)
            edits=json.loads((HERE/"source-edits.json").read_text())[member]
            for i,j,new in reversed(edits):lines[i:j]=new
            data="".join(lines).encode()
    if sha(data)!=row["public_sha256"]:raise ValueError("Migrated digest differs.")
    return data

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public_member");parser.add_argument("original",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.write_bytes(convert(args.public_member,args.original))
