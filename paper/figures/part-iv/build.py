"""Build the three Part IV figures and the relative-order example with pdfLaTeX."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

source = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as scratch:
    build = Path(scratch)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1795737600", FORCE_SOURCE_DATE="1",
               TEXINPUTS=str(build) + os.pathsep + os.environ.get("TEXINPUTS", ""))
    for figure in ("figure30", "figure31a", "figure31b", "figure31", "figure32", "figureJ_relative"):
        entry = r"\pdfinfoomitdate=1\pdftrailerid{}\pdfsuppressptexinfo=15\input{" + figure + ".tex}"
        result = subprocess.run(["pdflatex", "-jobname=" + figure, "-output-directory=" + str(build),
                                 "-halt-on-error", "-interaction=batchmode", entry], cwd=source, env=env)
        if result.returncode:
            raise SystemExit((build / (figure + ".log")).read_text(errors="replace")[-3000:])
    for figure in ("figure30", "figure31", "figure32", "figureJ_relative"):
        shutil.copyfile(build / (figure + ".pdf"), source / (figure + ".pdf"))
