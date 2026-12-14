"""Replay each reference transcript. No prior log is used as mathematical input."""
from pathlib import Path
import hashlib, json
import os, subprocess, sys, tempfile
ROOT=Path(__file__).resolve().parent
def compare(output, name):
    rows=[line.strip() for line in output.splitlines() if line.strip() and not line.startswith('linear section ')]
    actual=hashlib.sha256(('\n'.join(rows)).encode()).hexdigest()
    assert actual==json.loads((ROOT/'expected.json').read_text())[Path(name).stem],name
def run(td,script,args,name):
    out=subprocess.check_output([sys.executable,str(ROOT/script),*args],cwd=td,text=True)
    compare(out,name)
    print('verified',name,flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(tmp,'exact_conic.py',[],'exact_conic.log')
        run(tmp,'rulergcd.py',['4','7'],'rulergcd.log')
        run(tmp,'seven.py',[],'seven.log')
        for f in sorted(Path(tmp).glob('seven_*.log')):compare(f.read_text(),f.name)
        for s,u in ((4,7),(7,4),(15,29)):
            run(tmp,'cover.py',['--s',str(s),'--u',str(u),'--p','101'],f'line_101_{s}_{u}.log')
    print('All characteristic-zero and complete projective-line certificates passed.')
