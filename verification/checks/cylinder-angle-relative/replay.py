"""Recompute every exact certificate in a temporary directory beside no input files."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
stages=[('derive.py','forms.json'),('mixing_cut.py','plane_forms.json'),
        ('cubic_audit.py','dual_denominators.json'),('verify_forms.py',None),
        ('quartic_controls.py',None)]
with TemporaryDirectory() as temp:
    dest=Path(temp)
    for script,artifact in stages:
        result=subprocess.run([sys.executable,'-u',str(root/script)],cwd=dest,capture_output=True,text=True)
        if result.returncode:
            print(result.stdout, result.stderr)
            raise SystemExit(result.returncode)
        if artifact:
            assert json.loads((dest/artifact).read_text())==json.loads((root/'certificates'/artifact).read_text())
        print(script, 'passed', flush=True)
        if not artifact or script=='cubic_audit.py': print(result.stdout, end='', flush=True)
print('Complete replay passed.')
