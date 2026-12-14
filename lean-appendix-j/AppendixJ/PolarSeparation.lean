import AppendixJ.PolarSpan

namespace Ericksen.AppendixJ.Polar
noncomputable section
set_option maxHeartbeats 1500000
local notation "W" => Fin 6 → ℂ

/-- The rows of our small linear system live in the dual of the
six-dimensional space of coefficients. -/
def pairing (b : W) : (W) →ₗ[ℂ] ℂ where
  toFun r := ∑ i, b i*r i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum,mul_left_comm]

theorem pairing_eq (b r : W) : pairing b r = ∑ i, b i*r i := rfl

theorem represent (f : (W) →ₗ[ℂ] ℂ) : ∃ b, f = pairing b := by
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  have e : ∑ i, x i • (Pi.single i 1 : W) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ i, x i • (Pi.single i 1 : W)) := by rw [e]
    _ = _ := by simp [map_sum,pairing_eq,mul_comm]

theorem separate (S : Submodule ℂ (W)) (x : W) (h : x ∉ S) :
    ∃ b, S ≤ LinearMap.ker (pairing b) ∧ pairing b x ≠ 0 := by
  let B := Module.Free.chooseBasis ℂ ((W) ⧸ S)
  have e : ∃ i, B.repr (S.mkQ x) i ≠ 0 := by
    by_contra! he
    apply h
    apply (Submodule.Quotient.mk_eq_zero S).mp
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext he
  obtain ⟨i,hi⟩ := e
  obtain ⟨b,hb⟩ := represent ((B.coord i).comp S.mkQ)
  refine ⟨b,?_,?_⟩
  · rw [← hb]
    intro y hy
    have r : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
    simp [LinearMap.mem_ker,r]
  · rw [← hb]
    exact hi

/-- No choice of a nonsingular minor or of a particular nonzero
component of a kernel vector is required. -/
theorem separation_iff (A : Set (W)) (x : W) :
    x ∉ Submodule.span ℂ A ↔ ∃ b, (∀ y ∈ A, pairing b y = 0) ∧ pairing b x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨b,e,n⟩ := separate _ x h
    exact ⟨b,fun _ hy => e (Submodule.subset_span hy),n⟩
  · rintro ⟨b,e,n⟩ h
    have le : Submodule.span ℂ A ≤ LinearMap.ker (pairing b) :=
      Submodule.span_le.mpr fun y hy => e y hy
    exact n (le h)

end
end Ericksen.AppendixJ.Polar
