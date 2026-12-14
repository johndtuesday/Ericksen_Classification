"""Run the independent row checks against frozen certificates in a clean temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,subprocess,sys
root=Path(__file__).resolve().parent
with TemporaryDirectory() as temp:
    for f in (root/'certificates').glob('*.json'):
        shutil.copy2(f,Path(temp)/f.name)
    for script in ['spectrum.py','verify.py']:
        subprocess.run([sys.executable,'-u',str(root/script)],cwd=temp,check=True)
