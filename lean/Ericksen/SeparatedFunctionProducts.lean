import Ericksen.RankOneReadings
import Ericksen.LocalAffineIndependence
namespace Ericksen.OneTwist
noncomputable section
open Set
open scoped BigOperators

/-- The sum of a rank-one array against product evaluations is the product of
the two evaluated linear combinations. -/
theorem outer_product_reading {I J : Type} [Fintype I] [Fintype J]
    (f a : I → ℂ) (g b : J → ℂ) :
    (∑ p : I × J, (f p.1*g p.2)*(a p.1*b p.2)) = (∑ i, a i*f i)*(∑ j, b j*g j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

/-- If no two nonzero coefficient vectors yield an identically vanishing
product of evaluations, every prescribed product function has finitely many
rank-one coefficient arrays. The scalar ambiguity between factors is absorbed
by recording their outer product. -/
theorem finite_function_product_arrays {I J Z : Type} [Fintype I] [Fintype J]
    (f : I → Z → ℂ) (g : J → Z → ℂ)
    (regular : ∀ (a : I → ℂ) (b : J → ℂ), (∀ z, (∑ i, a i*f i z)*(∑ j, b j*g j z) = 0) → a = 0 ∨ b = 0)
    (value : Z → ℂ) :
    {M | minorZero M ∧ ∀ z, ∑ p : I × J, (f p.1 z*g p.2 z)*M p = value z}.Finite := by
  classical
  apply finite_rank_one_readings
  intro M hm hz
  funext ij
  obtain ⟨i,j⟩ := ij
  have e := regular (fun k => M (k,j)) (fun l => M (i,l)) (by
    intro z; rw [← outer_product_reading (fun k => f k z) _ (fun l => g l z) _]
    calc
      _ = ∑ p : I × J, M (i,j)*((f p.1 z*g p.2 z)*M p) := by
        apply Finset.sum_congr rfl; rintro ⟨k,l⟩ _
        dsimp only; rw [← hm i j k l]; ring
      _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero])
  rcases e with e | e
  · exact congrFun e i
  · exact congrFun e j

/-- The profile, constant, and coordinate evaluations on the open interval.
Their column order fixes the normalization used to recover both affine shifts. -/
def affineColumns {u v : ℝ} (F : ℝ → ℝ) (j : Fin 3) (z : Ioo u v) : ℂ :=
  ![(F z : ℂ), 1, (z.val : ℂ)] j

/-- A continuous independent family and the three affine profile columns have
the product separation property on any open interval where the profile's
second derivative is everywhere nonzero. -/
theorem affine_columns_regular {u v : ℝ} {F : ℝ → ℝ}
    (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0)
    {I : Type} [Fintype I] (f : I → Ioo u v → ℂ)
    (ind : LinearIndependent ℂ f) (cont : ∀ i, Continuous (f i))
    (a : I → ℂ) (b : Fin 3 → ℂ)
    (h : ∀ z, (∑ i, a i*f i z)*(∑ j, b j*affineColumns F j z) = 0) : a = 0 ∨ b = 0 := by
  classical
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have nz : ∃ z, (∑ i, a i*f i z) ≠ 0 := by
    by_contra! none
    apply ha; funext i
    apply Fintype.linearIndependent_iff.mp ind a _ i
    funext z; simpa using none z
  obtain ⟨p,hp⟩ := nz
  have contSum : Continuous (fun z => ∑ i, a i*f i z) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (cont i)
  have q := continuous_affine_product_regular curv contSum hp
    (a := b 0) (b := b 1) (c := b 2) (by
      intro z; simpa [Fin.sum_univ_succ,affineColumns,add_assoc] using h z)
  funext j; fin_cases j <;> first | exact q.1 | exact q.2.1 | exact q.2.2

end
end Ericksen.OneTwist
