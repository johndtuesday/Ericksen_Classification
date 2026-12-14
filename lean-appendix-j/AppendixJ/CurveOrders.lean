import AppendixJ.MovingInverse

namespace Ericksen.AppendixJ
variable {K X : Type*} [Field K] [Algebra ℂ K]

/-- Input from a complete curve. Each place has a ring of regular
elements and an order on nonzero rational functions. Only the principal
divisor theorem, multiplicativity, and regularity are used below. -/
structure CurveOrders (K X : Type*) [Field K] [Algebra ℂ K] where
  regular : X → Subring K
  constant : ∀ x c, algebraMap ℂ K c ∈ regular x
  ord : X → K → ℤ
  product : ∀ x a b, a ≠ 0 → b ≠ 0 → ord x (a*b) = ord x a + ord x b
  good : ∀ x a, a ≠ 0 → a ∈ regular x → 0 ≤ ord x a
  principal : ∀ a, a ≠ 0 → ∃ S : Finset X, (∀ x ∉ S, ord x a = 0) ∧ ∑ x ∈ S, ord x a = 0

variable (D : CurveOrders K X)

theorem order_one (x : X) : D.ord x 1 = 0 := by
  have h := D.product x 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem order_unit (x : X) {a : K} (nz : a ≠ 0) (reg : a ∈ D.regular x)
    (back : a⁻¹ ∈ D.regular x) : D.ord x a = 0 := by
  have h := D.product x a a⁻¹ nz (inv_ne_zero nz)
  rw [mul_inv_cancel₀ nz,order_one] at h
  have p := D.good x _ nz reg
  have q := D.good x _ (inv_ne_zero nz) back
  omega

theorem order_constant (x : X) {c : ℂ} (nz : c ≠ 0) :
    D.ord x (algebraMap ℂ K c) = 0 := by
  refine order_unit D x (fun h => nz ((algebraMap ℂ K).injective (h.trans (map_zero _).symm))) (D.constant x c) ?_
  · rw [← map_inv₀]; exact D.constant x _

/-- The coefficient of a meromorphic frame at x is its multiple of
a local regular frame. Only its order depends on the divisor. -/
structure FrameDegree (a : X → K) (S : Finset X) (d : ℤ) : Prop where
  nz : ∀ x, a x ≠ 0
  outside : ∀ x ∉ S, D.ord x (a x) = 0
  degree : ∑ x ∈ S, D.ord x (a x) = d

variable {D} {a : X → K} {S : Finset X} {d : ℤ}

/-- If a nonzero rational function has order at least that of a
given frame everywhere, the degree of the frame cannot be positive. -/
theorem order_dominates (fr : FrameDegree D a S d) {y : K} (ny : y ≠ 0)
    (le : ∀ x, D.ord x (a x) ≤ D.ord x y) : d ≤ 0 := by
  classical
  obtain ⟨T,out,z⟩ := D.principal y ny
  have h := Finset.sum_le_sum (s := S ∪ T) (fun i _ => le i)
  have u : ∑ i ∈ S ∪ T, D.ord i (a i) = d :=
    (Finset.sum_subset Finset.subset_union_left (fun i _ n => fr.outside i n)).symm.trans fr.degree
  have v : ∑ i ∈ S ∪ T, D.ord i y = 0 :=
    (Finset.sum_subset Finset.subset_union_right (fun i _ n => out i n)).symm.trans z
  exact u ▸ v ▸ h

theorem order_matches (fr : FrameDegree D a S d) {y : K} (ny : y ≠ 0)
    (same : ∀ x, D.ord x (a x) = D.ord x y) : d = 0 := by
  obtain ⟨T,out,z⟩ := D.principal y ny
  classical
  have u : ∑ i ∈ S ∪ T, D.ord i (a i) = d :=
    (Finset.sum_subset Finset.subset_union_left (fun i _ n => fr.outside i n)).symm.trans fr.degree
  have v : ∑ i ∈ S ∪ T, D.ord i y = 0 :=
    (Finset.sum_subset Finset.subset_union_right (fun i _ n => out i n)).symm.trans z
  exact u.symm.trans ((Finset.sum_congr rfl (fun i _ => same i)).trans v)

/-- A regular section of the dual of a positive-degree line vanishes.
The coefficients in local dual frames are y / a(x). -/
theorem negative_section (fr : FrameDegree D a S d) (pos : 0 < d) (y : K)
    (reg : ∀ x, y / a x ∈ D.regular x) : y = 0 := by
  by_contra ny
  apply (not_le_of_gt pos) (order_dominates fr ny ?_)
  intro x
  have z := div_ne_zero ny (fr.nz x)
  have n := D.good x _ z (reg x)
  have h := D.product x _ _ z (fr.nz x)
  rw [div_mul_cancel₀ _ (fr.nz x)] at h
  omega

end Ericksen.AppendixJ
