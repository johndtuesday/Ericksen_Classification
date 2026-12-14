import Ericksen.KillingLengthDistance
import Mathlib.MeasureTheory.Measure.WithDensity
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Local
open scoped ENNReal
noncomputable section

/-- Riemannian area in the given parameter coordinates, using the square
root of the exact Gram determinant as its Lebesgue density. -/
def killingPlaneArea (s : ℝ × ℝ → V) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p=>ENNReal.ofReal (Real.sqrt (s p 0*s p 1*s p 2)))

/-- All Borel area measurements are comparable with planar Lebesgue
measure. The lower constant is the square root of the cube of the minimum share. -/
theorem killing_area_comparison (s : ℝ × ℝ → V) {δ : ℝ} (hd : 0<δ)
    (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1) :
    ENNReal.ofReal (Real.sqrt (δ^3)) • volume ≤ killingPlaneArea s ∧ killingPlaneArea s≤volume := by
  have bounds (p : ℝ × ℝ) : δ^3≤s p 0*s p 1*s p 2 ∧ s p 0*s p 1*s p 2≤1 := by
    have pos (i) := hd.le.trans (share p i)
    have upper (i) : s p i≤1:=sum p ▸ Finset.single_le_sum (f:=s p) (fun j _=>pos j) (Finset.mem_univ _)
    constructor
    · simpa [pow_succ,pow_two] using mul_le_mul (mul_le_mul (share p 0) (share p 1) hd.le (pos 0)) (share p 2) hd.le (mul_nonneg (pos 0) (pos 1))
    · simpa using mul_le_mul (mul_le_mul (upper 0) (upper 1) (pos 1) zero_le_one) (upper 2) (pos 2) (by norm_num : (0:ℝ)≤1*1)
  constructor
  · rw [←withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun p=>ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (bounds p).1))
  · have h : killingPlaneArea s≤volume.withDensity (fun _=>(1:ℝ≥0∞)) :=
      withDensity_mono (Eventually.of_forall fun p=>by simpa using ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (bounds p).2))
    simpa [withDensity_const] using h

/-- The uniformly positive normalized section has infinite total area. -/
theorem killing_plane_area_infinite (s : ℝ × ℝ → V) {δ : ℝ} (hd : 0<δ)
    (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1) : killingPlaneArea s univ=⊤ := by
  have h:=(killing_area_comparison s hd share sum).1 univ
  have co : ENNReal.ofReal (Real.sqrt (δ^3))≠0:=ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have un : (volume : Measure (ℝ × ℝ)) univ=⊤ := by
    rw [Measure.volume_eq_prod,←Set.univ_prod_univ,Measure.prod_prod,Real.volume_univ];simp
  simpa [Measure.smul_apply,un,co] using h

/-- Area of an intrinsic ball of radius R is at most (2R/δ)². The ordinary
product norm has square balls with exactly this Euclidean area. -/
theorem killing_ball_area_quadratic (s : ℝ × ℝ → V) (reg : Continuous s) {δ : ℝ} (hd : 0<δ)
    (share : ∀ p i,δ≤s p i) (sum : ∀ p,∑ i,s p i=1) (p : ℝ × ℝ) (R : ℝ) :
    killingPlaneArea s {q|killingLengthDist s p q<R}≤(ENNReal.ofReal (2*R/δ))^2 := by
  have cmp:=(killing_distance_laws reg hd (killing_speed_comparison s hd share sum)).1
  have sub : {q|killingLengthDist s p q<R}⊆Metric.ball p (R/δ) := by
    intro q h
    rw [Metric.mem_ball,dist_comm,lt_div_iff₀ hd,mul_comm]
    exact (cmp p q).1.trans_lt h
  apply ((killing_area_comparison s hd share sum).2 _).trans
  apply (measure_mono sub).trans
  rw [←ball_prod_same p.1 p.2,Measure.volume_eq_prod,Measure.prod_prod]
  simp [Real.ball_eq_Ioo,Real.volume_Ioo,pow_two,show p.1+R/δ-(p.1-R/δ)=2*R/δ by ring,show p.2+R/δ-(p.2-R/δ)=2*R/δ by ring]

end
end Ericksen.OneTwist
