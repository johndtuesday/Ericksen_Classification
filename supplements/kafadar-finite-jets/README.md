# Kafadar’s finite-jet arguments

The [mathematical note](Kafadar_finite_jet_audit.pdf) examines the finite deductions in Lemmas 2–4 of Kafadar, [*On Ericksen’s Problem*](https://doi.org/10.1007/BF00252185), *Archive for Rational Mechanics and Analysis* **47** (1972), 15–27. The relevant passages occur on pp. 24–25 and use equations (2.12)–(2.24), (2.28), and (4.3)–(4.5). See also §2.1.3 of the [classification manuscript](../../paper/Universal_Deformations.pdf).

The four families of witnesses cover every positive simple spectrum. There is one for Lemma 2, one for each alternative in Lemma 3, and one for Lemma 4. In each case, the displayed finite conditions at a point admit data that violate the proposed inference. A solution on a neighborhood must satisfy further compatibility conditions. **The witnesses do not refute the geometric conclusions.** In particular, the audit of Lemma 3 leaves open what an omitted argument might establish.

The note distinguishes identities valid across the spectrum from further calculations at the rational benchmark $c=(1/2,1,2)$. The frame construction realizes the benchmark jets by genuine local analytic frames. It makes no assertion that these frames solve the field equations on a neighborhood.

## Reproduce the calculation

From this directory with Python 3, run

~~~sh
python -m pip install -r requirements.txt
python verify.py > replay-local.txt
diff -u replay.txt replay-local.txt
sha256sum --check SHA256SUMS
~~~

The [verifier](verify.py) uses exact rational and rational-function arithmetic with SymPy 1.14.0. It regenerates [witnesses.json](witnesses.json) deterministically. The last two commands compare the transcript with the [recorded output](replay.txt) and verify the regenerated data against the supplied checksums.

- [equations.py](equations.py) transcribes 36 cyclic residuals and independently calculates curvature and force using Kafadar’s bracket convention.
- [frame_realization.py](frame_realization.py) reconstructs the four benchmark jets using the Cayley transform. Data indices start at zero, while the note numbers directions from one. For ordered second derivatives the outer index comes first.
- [LaTeX source](Kafadar_finite_jet_audit.tex) gives the derivations and the scope of the extension tests. Compile twice with pdfLaTeX.

This audit is separate from the [registered classification checks](../../verification/README.md) and the Lean development. Kafadar’s article is cited by DOI and is not distributed here.
