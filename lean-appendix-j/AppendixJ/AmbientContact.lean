import AppendixJ.ImplicitGraph
import AppendixJ.RelativeContact

namespace Ericksen.AppendixJ
open Set Filter MvPolynomial
open scoped Topology

/-- J.S5 in ambient cut coordinates. The pivot equations reconstruct the
eliminated slots, the quadratic test treats the base with free mixing, and
algebraic noncontainment isolates the last coordinate on the cylinder.
The necessary base equations and their uniform remainder are hypotheses. -/
theorem ambient_relative_contact {ι E N F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ι → Polynomial ℂ) (I : Ideal (MvPolynomial ι ℂ))
    (a : ℂ) (v : N) (S : Set ((ℂ × E) × N)) (baseSet : Set (ℂ × E))
    (rows : (ℂ × E) × N → N) (base : (ℂ × E) →L[ℂ] N) (pivot : N ≃L[ℂ] N)
    (center : rows ((a,0),v) = 0)
    (deriv : HasStrictFDerivAt rows
      (base.comp (ContinuousLinearMap.fst ℂ (ℂ × E) N) +
        (pivot : N →L[ℂ] N).comp (ContinuousLinearMap.snd ℂ (ℂ × E) N)) ((a,0),v))
    (project : ∀ᶠ z in 𝓝 ((a,(0 : E)),v), z ∈ S → z.1 ∈ baseSet ∧ rows z = 0)
    (ordinary : ∃ u : ℂ, ∃ f ∈ I, eval (fun i => (L i).eval u) f ≠ 0)
    (onLine : ∀ u : ℂ, (u,(0 : E)) ∈ baseSet → ∀ f ∈ I, eval (fun i => (L i).eval u) f = 0)
    (Q R : ℂ → E → F) (C : ℝ)
    (regular : ∀ y ∈ Metric.sphere (0 : E) 1, ContinuousAt (Function.uncurry Q) (a,y))
    (quad : ∀ α (t : ℝ) y, Q α (t • y) = t^2 • Q α y)
    (noDirection : ∀ y, Q a y = 0 → y = 0)
    (remainder : ∀ᶠ b in 𝓝 (a,(0 : E)), b ∈ baseSet → ‖R b.1 b.2-Q b.1 b.2‖ ≤ C*‖b.2‖^3)
    (necessary : ∀ᶠ b in 𝓝 (a,(0 : E)), b ∈ baseSet → R b.1 b.2 = 0) :
    ∀ᶠ z in 𝓝 ((a,(0 : E)),v), z ∈ S → z = ((a,0),v) := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨g, hg, _, _, graph⟩ := implicit_normal_graph rows ((a,0),v) center base pivot deriv
  have normals := relative_normal_isolation a Q R baseSet C regular quad noDirection remainder
  have reduced := isolate_relative_contact L I baseSet a ordinary onLine (by
    filter_upwards [normals,necessary] with b hn hr hb using hn hb (hr hb))
  filter_upwards [project,graph, continuous_fst.continuousAt.tendsto.eventually reduced]
    with z hp hg' hr hz
  obtain ⟨hb, hrow⟩ := hp hz
  have first := hr hb
  exact Prod.ext first ((hg' hrow).trans ((congrArg g first).trans hg))

end Ericksen.AppendixJ
