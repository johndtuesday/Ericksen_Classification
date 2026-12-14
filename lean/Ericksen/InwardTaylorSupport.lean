import Ericksen.OutwardMeridianCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficient of radial order n and scaled-label order k contributed by the
nonlinear part of a field. A composition accounts for the positive radial orders;
the inner finite sum accounts for all distributions of the label order. -/
def inwardNonlinearCoeff (F : FormalMultilinearSeries ℝ E E) (u : ℕ → ℕ → E) (n k : ℕ) : E :=
  ∑ c : Composition n, if 2≤c.length then
    ∑ v : Fin c.length → Fin (k+1), if ∑ i,(v i).val=k then
      F c.length (fun i => u (c.blocksFun i) (v i)) else 0 else 0

/-- Each nonlinear product loses at least two powers of the scaled label
when all lower positive radial orders lose at least one. -/
theorem inward_nonlinear_vanish (F : FormalMultilinearSeries ℝ E E) (u : ℕ → ℕ → E)
    {n k : ℕ} (hn : 0<n) (hk : n≤k+1)
    (lower : ∀ m : ℕ, m < n → ∀ i : ℕ, m ≤ i → u m i = 0) : inwardNonlinearCoeff F u n k=0 := by
  classical
  apply sum_eq_zero
  intro c _
  split_ifs with len
  · apply sum_eq_zero; intro v _
    split_ifs with weight
    · have small := (Composition.ne_single_iff hn).mp (show c≠Composition.single n hn from
        fun eq => by have := (Composition.eq_single_iff_length hn).mp eq; omega)
      have hits : ∃ i,c.blocksFun i≤(v i).val := by
        by_contra! all
        have total := sum_le_sum (s:=univ) fun i _ => Nat.succ_le_of_lt (all i)
        simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
          smul_eq_mul,mul_one,weight,c.sum_blocksFun] at total
        omega
      obtain ⟨i,hi⟩ := hits
      exact (F c.length).map_coord_zero i (lower _ (small i) _ hi)
    · rfl
  · rfl

/-- Taylor identities of the two rescaled equations, with the radial identity
required only on the diagonal and the axial identity only above it. -/
structure InwardTaylorEquations (u : ℕ → ℕ → E) (A B : E →L[ℝ] E)
    (R Z : FormalMultilinearSeries ℝ E E) : Prop where
  base : ∀ k,u 0 k=0
  diagonal : ∀ n,0<n → A (u n n)+inwardNonlinearCoeff R u n n=0
  axial : ∀ n,0<n → ∀ k,n≤k → ((k+1:ℕ):ℝ) • u n (k+1)=B (u n k)+inwardNonlinearCoeff Z u n k

/-- On a hyperbolic radial chart each row of positive radial order n has scaled-label
degree at most n−1. The diagonal radial equation removes the diagonal coefficient;
the axial recursion then removes every coefficient above it. -/
theorem inward_strict_support {u : ℕ → ℕ → E} {A B : E →L[ℝ] E}
    {R Z : FormalMultilinearSeries ℝ E E} (ha : Function.Injective A)
    (eqs : InwardTaylorEquations u A B R Z) : ∀ n k,n≤k → u n k=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n prev =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun k _ => eqs.base k
    have vanish (F : FormalMultilinearSeries ℝ E E) (k) (hk : n≤k+1) :=
      inward_nonlinear_vanish F u hn hk prev
    have diag : u n n=0 := ha (by simpa only [vanish R n (by omega),add_zero,map_zero] using eqs.diagonal n hn)
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact diag
    | succ k hk ih =>
      have h := eqs.axial n hn k hk
      rw [ih,map_zero,vanish Z k (by omega),add_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (by positivity)

end
end Ericksen.Plane.CylinderModes
