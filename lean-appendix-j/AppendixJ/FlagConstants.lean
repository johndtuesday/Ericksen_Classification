import AppendixJ.FlagResidue

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] [Algebra ℂ K] {D : CurveOrders K X}
variable {m : ℕ} {S : ScaleAtlas K X m} {A : Matrix (Fin m) (Fin 3) K}
variable {F : CurveFrame K} {p v : Fin 3 → K} {δ : Derivation ℂ K K} {f : X → K}

/-- A nonzero differential constant has zero order at each place. -/
theorem differential_order_zero (U : ScalarResidues D δ f) (x : X)
    (u : K) (du : δ u = 0) (nz : u ≠ 0) : D.ord x u = 0 := by
  have h := U.logarithm x u nz
  rw [du,zero_div,map_zero] at h
  exact_mod_cast h.symm

/-- Subtract the complex residue value. A nonzero difference would
have both positive and zero order. -/
theorem differential_constant (U : ScalarResidues D δ f) (x : X)
    (u : K) (du : δ u = 0) : ∃ c : ℂ, u = algebraMap ℂ K c := by
  by_cases n : u = 0
  · exact ⟨0,by simp [n]⟩
  obtain ⟨c,h⟩ := U.residueField x u (differential_order_zero U x u du n)
  refine ⟨c,?_⟩
  by_contra ne
  have e := differential_order_zero U x _ (by rw [map_sub,du,Derivation.map_algebraMap,sub_self])
    (sub_ne_zero.mpr ne)
  exact (h.resolve_left ne).ne e.symm

variable (B : CurveDifferential S A F) (C : ScaleFlag S A F.h)

def liftEvaluation (x : X) : (Fin 3 → K) →ₗ[ℂ] K where
  toFun w := differentialLift B C x ⬝ᵥ w
  map_add' := dotProduct_add _
  map_smul' := fun _ _ => dotProduct_smul _ _ _

include C in
theorem spatial_constant (U : ScalarResidues D B.δ B.f) (x : X)
    (u : K) (du : ∀ i, F.D i u = 0) : ∃ c : ℂ, u = algebraMap ℂ K c := by
  apply differential_constant U x
  by_cases nu : u = 0
  · rw [nu,map_zero]
  have e : logRow F u = 0 := by ext; simp [logRow,du]
  have eq := differential_lift_log B C x u
  rw [e,dotProduct_zero] at eq
  exact (div_eq_zero_iff.mp eq.symm).resolve_right nu

/-- Pull scalar residues back to horizontal rows. On other rows the
chosen lifts give a linear extension whose values are immaterial. -/
def horizontal_residues (loc : ScalePlaces D S) (dim : m = 1)
    (U : ScalarResidues D B.δ B.f) (x₀ : X)
    (hp : A *ᵥ p = 0) (ep : F.h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0)
    (ev : F.h ⬝ᵥ v = 0) (nv : v ≠ 0) (L : CurveLines D) (ls : L.scaleFrame = S.σ) :
    CurveResidues L F p v where
  constants := spatial_constant B C U x₀
  res x := (U.res x).comp (liftEvaluation B C x)
  logarithm x u nu := by
    change U.res x (differentialLift B C x ⬝ᵥ logRow F u) = _
    rw [differential_lift_log,U.logarithm x u nu]
  regular x w _ _ reg := by
    rw [ls] at reg
    obtain ⟨a,ra,e⟩ := differential_lift_regular B C loc x reg
    change U.res x (differentialLift B C x ⬝ᵥ w) = _
    rw [e,U.regular x a ra]
  total w wp wv T support := by
    have same (x : X) := horizontal_lift_change B C dim hp ep hv ev nv wp wv x x₀
    change ∑ x ∈ T, U.res x (differentialLift B C x ⬝ᵥ w) = 0
    refine (Finset.sum_congr rfl (fun x _ => congrArg (U.res x) (same x))).trans (U.total _ T ?_)
    intro x n
    rw [← same x]
    exact support x n

end Ericksen.AppendixJ
