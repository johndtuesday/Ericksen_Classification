"""Compile from clean auxiliaries, repeating pdfLaTeX until references stabilize."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import time
root=Path(__file__).resolve().parent
stem="Universal_Deformations"
release=root.parent/"build"
release.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,SOURCE_DATE_EPOCH="1795737600",FORCE_SOURCE_DATE="1")
# pdfTeX normally includes absolute figure paths and derives its trailer ID from
# the build directory. Both change when a reader extracts the same sources elsewhere.
identity = hashlib.sha256()
inputs = sorted([*root.glob("*.tex"), *(root / "roadmaps").glob("*.tex"), *(root / "figures").rglob("*.pdf"), *(root / "figures").glob("*.tex")])
for path in inputs:
    identity.update(path.relative_to(root).as_posix().encode() + bytes([0]))
    identity.update(hashlib.sha256(path.read_bytes()).digest())
trailer = identity.hexdigest()[:32].upper()
document = rf"\pdfsuppressptexinfo=7\relax\pdftrailerid{{{trailer}}}\input{{{stem}.tex}}"
with tempfile.TemporaryDirectory(prefix="paper-") as temp:
    out=Path(temp)
    env["TEXINPUTS"]=str(root)+os.pathsep+str(out)+os.pathsep+env.get("TEXINPUTS","")
    previous=None
    summaries=[]
    for number in range(1,7):
        start=time.monotonic()
        proc=subprocess.run(["pdflatex","-halt-on-error","-file-line-error","-interaction=nonstopmode",
                             "-output-directory",str(out),"-jobname="+stem,document],cwd=root,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=proc.stdout.decode(errors="replace")
        summaries.append(f"pass {number}: exit {proc.returncode}, {time.monotonic()-start:.2f} s")
        (release/"paper-build.log").write_text("\n".join(summaries)+"\n"+log.replace(str(out),"<build>").replace(str(root),"<paper>"))
        if proc.returncode:
            raise SystemExit(log[-3200:])
        state=tuple((out/(stem+ext)).read_bytes() for ext in (".aux",".out",".toc"))
        if state==previous and not re.search(r"undefined references|undefined citations|Rerun to get|multiply defined",log,re.I):
            break
        previous=state
    else:raise SystemExit("PDF references did not converge")
    shutil.copyfile(out/(stem+".pdf"),root/(stem+".pdf"))
    if os.environ.get("ERICKSEN_QA_DIR"):
        q=Path(os.environ["ERICKSEN_QA_DIR"]);q.mkdir(parents=True,exist_ok=True)
        for ext in (".aux",".out",".toc",".log",".figpos",".readpos"):
            f=out/(stem+ext)
            if f.exists():shutil.copyfile(f,q/f.name)
    print("\n".join(summaries))
