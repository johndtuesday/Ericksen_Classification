import AppendixJ.InvariantData

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1700000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {W I Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {s u : ℂ} (H : InvariantData W B) (q : I ∈ W.minimalPrimes)
    (sp : SimpleRuler s 1 u)
    (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x)))

/-- The geometric data are tested on the ambient cone, before selecting
the special orbit. -/
def OrbitTypes (s u : ℂ) (B : Matrix (Fin 17) (Fin 3) P) (Z : Ideal P) : Prop :=
  (∀ x ∈ zeroLocus Z, x ≠ 0 → B.map (eval x) = 0 ∧ HeisenbergReading s u x) ∨
  (∀ x ∈ zeroLocus Z, x ≠ 0 → (B.map (eval x)).rank = 1 ∧ CylinderReading x (B.map (eval x)))

include H q sp co

theorem InvariantData.orbit_types (sub : I ≤ Z) (m : MinimalPuncture (stateDeriv B) Z) :
    OrbitTypes s u B Z := by
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q sub m
  exact L.alternatives sp sub (H.fields q) fun x hx =>
    co x (zeroLocus_anti_mono (q.1.2.trans sub) hx)

theorem InvariantData.orbit_ring (sub : I ≤ Z) (m : MinimalPuncture (stateDeriv B) Z) :
    ∃ (y : ProjectiveReading Z) (e : (P ⧸ Z) ≃ₐ[ℂ] Polynomial ℂ),
      ∀ f, e (Ideal.Quotient.mkₐ ℂ Z f) = orbitPolynomial y.x f := by
  letI := m.prime
  obtain ⟨L⟩ := H.polynomial_family q sub m
  obtain ⟨x,hx,nx⟩ := m.meets
  exact L.minimal_ring (H.fields q) sp sub (fun y hy =>
    co y (zeroLocus_anti_mono (q.1.2.trans sub) hy)) (H.minimal_on q m) hx nx

/-- Each positive-dimensional component contains a weighted ray
of one of the two indicated types. -/
theorem InvariantData.exists_orbit (pos : 0 < Algebra.trdeg ℂ (P ⧸ I)) :
    ∃ Z : Ideal P, I ≤ Z ∧ Z.IsPrime ∧ MinimalPuncture (stateDeriv B) Z ∧
      OrbitTypes s u B Z ∧
      ∃ (y : ProjectiveReading Z) (e : (P ⧸ Z) ≃ₐ[ℂ] Polynomial ℂ),
        ∀ f, e (Ideal.Quotient.mkₐ ℂ Z f) = orbitPolynomial y.x f := by
  obtain ⟨Z,le,m⟩ := H.select q pos
  exact ⟨Z,le,m.prime,m,H.orbit_types q sp co le m,H.orbit_ring q sp co le m⟩

end Ericksen.AppendixJ
