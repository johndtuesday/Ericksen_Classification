# Ericksen’s problem for incompressible isotropic hyperelasticity

This project is the result of a human-directed collaboration between John A. Evans and ChatGPT on Ericksen’s problem. At its heart is a fascinating question. **Which incompressible deformations can be maintained in equilibrium, in the absence of body forces, for every homogeneous, isotropic elastic strain energy function?** The pressure and the tractions applied at the boundary may change with the material. The deformation must stay the same.

An express goal of this human–AI collaboration was *human understanding*, starting with the human investigator’s own understanding of the mathematics. That goal shaped which questions were pursued, which proofs were set aside, and how the arguments are presented. The [Preface from the Human Author](paper/Universal_Deformations.pdf#page=4) tells the story of the investigation and explains why the effort to verify one proof led to a different one.

**[Read the manuscript](paper/Universal_Deformations.pdf)** · **[Explore the interactive Universal Deformation Atlas](https://universal-deformation-atlas-six.leapingmedal8.chatgpt.site/)** · **[Compare the manuscript and Lean](supplements/manuscript-lean/Guide.pdf)**

## The six families

[![Six pairs of material and deformed patches showing an affine stretch, a plane bent into a cylinder, a cylinder opened into a plane, a cylinder mapped to a cylinder, a sphere mapped to a sphere, and a logarithmic cylinder.](paper/figures/case_atlas.png)](https://universal-deformation-atlas-six.leapingmedal8.chatgpt.site/)

*Figure 15 from the [manuscript](paper/Universal_Deformations.pdf#page=47). Follow the heavy line from the material patch in blue to the deformed patch in red. In the last example a straight radial line winds into a spiral. The view along the axis shows that it stays at one height.*

Try varying the parameters in the [atlas](https://universal-deformation-atlas-six.leapingmedal8.chatgpt.site/). Why do these very different shapes all admit equilibrium? What rules out a seventh family? Theorem 10.1 gives the local classification. Table 11 gives the parameter restrictions for each family.

## Where to begin

The manuscript is written for mechanicians learning the geometry, mathematicians coming to the mechanics, and readers interested in how a mathematical proof is developed and checked. The page numbers below are printed folios.

| If you are interested in… | Start here |
|---|---|
| The mechanics and the geometry | [Part I, p. 12](paper/Universal_Deformations.pdf#page=24) starts with a material particle. Section 9 shows why nine fixed polynomial energies suffice and how six can do the job. |
| The classification | [Part II, p. 34](paper/Universal_Deformations.pdf#page=46) states the theorem and illustrates the families. Parts III and IV explain how the principal stretches and twists separate the cases and how the proof returns to the original particle. |
| A particular proof | [Part V, p. 62](paper/Universal_Deformations.pdf#page=74) gives a case tree. Each appendix opens with a roadmap. The [notation guide](verification/notation-map.md) follows the frame measurements across disciplines. |
| How the arguments were checked | [Appendix K, pp. 203–205](paper/Universal_Deformations.pdf#page=215) explains the roles of the computations, the Lean proofs, and an independent review of a previous draft. |
| What the author learned | The [concluding remarks](paper/Universal_Deformations.pdf#page=218) trace the path from mechanics to differential geometry, through algebraic geometry, and back. |

## What the verification establishes

The [combined Lean proof](lean-appendix-j/integration/PaperClassification.lean) proves the incompressible classification at the original marked particle. For necessity at general $C^3$ regularity, **Morrey’s interior regularity theorem remains an explicit hypothesis**. It enters when the strain invariants vary. The smooth fixed-invariant case, sufficiency, and the compressible classification are independent of it. The [dimension bound](lean-appendix-j/integration/PaperDimension.lean) is proved in Lean.

A formal proof can establish a result by a different argument. The [reader’s guide](supplements/manuscript-lean/Guide.pdf) and its two companion volumes compare the steps side by side. [Volume I](supplements/manuscript-lean/Classification.pdf) follows the classification through Appendix I. [Volume II](supplements/manuscript-lean/Appendix_J_Comparison.pdf) follows Appendix J. Each comparison identifies the manuscript pages, formal statements, and what the next step uses.

| Material | What you can check |
|---|---|
| [Classification in Lean](lean/README.md) | The constitutive tests, geometric reductions, classification, and converse. The [main map](paper-lean-map.tsv) links the declarations to the manuscript. |
| [Dimension proof and joint results](lean-appendix-j/README.md) | The dimension estimate in the original compatibility ring and its application to the classification. The [dependency record](lean-appendix-j/evidence/checks.txt) distinguishes the hypotheses used by each result. |
| [Computational checks](verification/README.md) | The inputs, exact calculations, and recorded outputs for 34 jobs across the proof. Some check supplementary examples. |
| [Kafadar finite-jet audit](supplements/kafadar-finite-jets/README.md) | Four witnesses to insufficient pointwise deductions in the classical arguments. The geometric conclusions concern an open set and require separate arguments. |
| [Proof records and provenance](verification/release/README.md) | How to trace a result to its sources, distinguish historical assessments from current claims, and check the distributed files. |

## Citation and reuse

If you use the mathematics, please cite the manuscript.

> Evans, John A. (2026). [*Ericksen’s Problem for Incompressible Isotropic Hyperelasticity: Classification via Geometric Exclusion and Algebraic Rigidity*](paper/Universal_Deformations.pdf). Unpublished manuscript.

For a result in Lean, please also give the commit and the declaration name. For a computational check, give the commit and the job identifier from the [registry](verification/registry.json). The [citation file](CITATION.cff) gives the preferred reference. The [preface](paper/Universal_Deformations.pdf#page=4) describes how John A. Evans and ChatGPT worked together.

The manuscript, illustrations, and expository supplements are available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean proofs, verification programs, and build tools use [Apache 2.0](LICENSES/Apache-2.0.txt). See [Licensing and attribution](LICENSE.md) for the treatment of mixed folders, data, and third-party material.

## Reproducing the work

The PDFs are ready to read. For the following checks, run commands from the repository root. Use Python 3.12 and a fresh environment. The [LaTeX source](paper/Universal_Deformations.tex) requires pdfLaTeX, TikZ, the LaTeX extra and science packages, and Latin Modern fonts.

~~~sh
python -m pip install --only-binary=:all: -r requirements.txt PyMuPDF==1.26.6
make manifest
make check
~~~

`make manifest` checks the distributed files against their SHA-256 digests. Run it before rebuilding. `make check` checks the typeset paper, declaration maps, registered inputs, saved outputs, and main Lean source hashes. To rebuild the paper or rerun the computations, use the following targets independently.

~~~sh
make paper
python paper/check.py
make verify-full
~~~

The [verification guide](verification/README.md) explains how to run a single calculation. The [companion](supplements/manuscript-lean/README.md) and [finite-jet audit](supplements/kafadar-finite-jets/README.md) have separate reproduction instructions.

For Lean, install elan and Git. Both projects pin Lean 4.19.0 and their dependencies. The first two targets below check the individual projects. The last checks the connection between them.

~~~sh
(cd lean && lake exe cache get)
(cd lean-appendix-j && lake exe cache get)
make lean
make lean-j
make lean-joint
~~~

On GitHub, the [joint Lean workflow](.github/workflows/lean-joint.yml) runs on demand and when a full release is published. It checks how the two proofs fit together. The [verification guide](verification/release/README.md#checking-the-joint-proof-on-github) explains how to start a run, read its transcript, and reproduce it locally.

For correspondence, contact [John A. Evans](mailto:john.a.evans@colorado.edu), University of Colorado Boulder.
