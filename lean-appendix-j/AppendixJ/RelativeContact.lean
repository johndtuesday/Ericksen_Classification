import AppendixJ.CylinderLine
import AppendixJ.CertifiedNormals

namespace Ericksen.AppendixJ
open Set Filter MvPolynomial
open scoped Topology

/-- Last local step of J.S5 in an implicit graph chart. The component ideal
excludes one point anywhere on this line; its restriction to the line therefore
has finitely many zeros. Uniform normal isolation at the contact then isolates
the entire two-cut section, including the free mixing parameter. -/
theorem isolate_relative_contact {ι E : Type*} [TopologicalSpace E] [Zero E]
    (L : ι → Polynomial ℂ) (I : Ideal (MvPolynomial ι ℂ))
    (S : Set (ℂ × E)) (a : ℂ)
    (ordinary : ∃ u : ℂ, ∃ f ∈ I, eval (fun i => (L i).eval u) f ≠ 0)
    (onLine : ∀ u : ℂ, (u, (0 : E)) ∈ S → ∀ f ∈ I, eval (fun i => (L i).eval u) f = 0)
    (normal : ∀ᶠ z : ℂ × E in 𝓝 (a, 0), z ∈ S → z.2 = 0) :
    ∀ᶠ z : ℂ × E in 𝓝 (a, 0), z ∈ S → z = (a, 0) := by
  let angles : Set ℂ := {u | ∀ f ∈ I, eval (fun i => (L i).eval u) f = 0}
  have finite : angles.Finite := finite_contact_of_ordinary_point L I ordinary
  have closed : IsClosed (angles \ {a}) := (finite.diff (t := {a})).isClosed
  have avoid : (angles \ {a})ᶜ ∈ 𝓝 a := closed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [normal, continuous_fst.continuousAt.preimage_mem_nhds avoid] with z hz ha
  intro mem
  have zero := hz mem
  have h : z.1 ∈ angles := onLine _ (by simpa [← zero] using mem)
  have first : z.1 = a := by
    by_cases eq : z.1 = a
    · exact eq
    · exact False.elim (ha ⟨h, eq⟩)
  exact Prod.ext first zero

end Ericksen.AppendixJ
