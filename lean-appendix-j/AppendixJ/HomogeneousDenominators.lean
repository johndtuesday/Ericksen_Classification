import AppendixJ.ProjectiveReadings
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option maxHeartbeats 1300000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} (G : GenericSlice K Z)

/-- A representative of the function a on the cone, with numerator
and denominator of the same weight. -/
def homogeneousDenominators (a : K) : Set P :=
  {d | ∃ (n : ℕ) (b : P), IsWeightedHomogeneous cylinderWeight d n ∧
    IsWeightedHomogeneous cylinderWeight b n ∧ a * G.φ d = G.φ b}

variable {x : Fin 17 → ℂ} {y : ProjectiveReading Z} {t : ℂˣ}

theorem reading_before_scale (h : y.x = scale cylinderWeight t x) :
    x y.q ≠ 0 ∧ ∀ i, x i = x y.q ^ cylinderWeight i * y.x i := by
  have q := y.normalized
  rw [h,scale,y.slice.weight,pow_one] at q
  refine ⟨right_ne_zero_of_mul_eq_one q,fun i => ?_⟩
  rw [h,scale,← mul_assoc,← mul_pow,mul_comm (x y.q),q,one_pow,one_mul]

/-- Homogenize a polynomial of the normalized q-slice simultaneously
at a closed point before normalization and at the generic point.
An arbitrary larger weight is obtained by multiplying by X q. -/
theorem GenericSlice.homogenize (h : y.x = scale cylinderWeight t x) (f : P) :
    ∃ (n : ℕ) (b : P), IsWeightedHomogeneous cylinderWeight b n ∧
      eval x b = x y.q ^ n * eval y.x f ∧ G.φ b = G.φ (X y.q) ^ n * G.localMap y.q f := by
  have pow (n : ℕ) : IsWeightedHomogeneous cylinderWeight ((X y.q : P)^n) n := by
    simpa [y.slice.weight] using (isWeightedHomogeneous_X ℂ cylinderWeight y.q).pow n
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,isWeightedHomogeneous_C cylinderWeight c,by simp,?_⟩
    rw [pow_zero,one_mul]
    exact (G.φ.commutes c).trans ((orbitEval G.φ (G.φ (X y.q))⁻¹).commutes c).symm
  | add f g hf hg =>
    obtain ⟨m,b,bh,bx,be⟩ := hf
    obtain ⟨n,c,ch,cx,ce⟩ := hg
    refine ⟨m+n,b * X y.q ^ n + X y.q ^ m * c,(bh.mul (pow n)).add ((pow m).mul ch),?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,eval_X,bx,cx,pow_add,map_add]
      ring
    · rw [map_add,map_mul,map_mul,map_pow,map_pow,be,ce,pow_add,map_add]
      ring
  | mul_X f i hf =>
    obtain ⟨n,b,bh,bx,be⟩ := hf
    refine ⟨n+cylinderWeight i,b*X i,bh.mul (isWeightedHomogeneous_X ..),?_,?_⟩
    · rw [map_mul,bx,eval_X,(reading_before_scale h).2 i,map_mul,eval_X,pow_add]
      ring
    · have act : G.localMap y.q (X i) = (G.φ (X y.q))⁻¹ ^ cylinderWeight i * G.φ (X i) :=
        orbit_variable ..
      rw [map_mul,be,map_mul,act,pow_add,inv_pow]
      have nz := pow_ne_zero (cylinderWeight i) (G.survives y.slice)
      field_simp
      ring

/-- A local fraction supplies a homogeneous denominator which does
not vanish at any chosen point of the represented orbit. -/
theorem denominator_at_reading (h : y.x = scale cylinderWeight t x) {a : K}
    (reg : a ∈ G.ring y.q y.x) :
    ∃ d ∈ homogeneousDenominators G a, eval x d ≠ 0 := by
  obtain ⟨_,f,g,ng,eq,_⟩ := reg
  obtain ⟨m,b,bh,_,be⟩ := G.homogenize h f
  obtain ⟨n,d,dh,dx,de⟩ := G.homogenize h g
  have pow (k : ℕ) : IsWeightedHomogeneous cylinderWeight ((X y.q : P)^k) k := by
    simpa [y.slice.weight] using (isWeightedHomogeneous_X ℂ cylinderWeight y.q).pow k
  refine ⟨X y.q ^ m * d,⟨m+n,b * X y.q ^ n,(pow m).mul dh,bh.mul (pow n),?_⟩,?_⟩
  · rw [map_mul,map_mul,map_pow,map_pow,be,de,← eq]
    ring
  · rw [map_mul,map_pow,eval_X,dx]
    have nz := (reading_before_scale h).1
    exact mul_ne_zero (pow_ne_zero _ nz) (mul_ne_zero (pow_ne_zero _ nz) ng)

/-- Existence of a representative for every nonvertex point. -/
def CoversPuncture (Z : Ideal P) : Prop :=
  ∀ x ∈ zeroLocus Z, x ≠ 0 → ∃ (y : ProjectiveReading Z) (t : ℂˣ), y.x = scale cylinderWeight t x

theorem coordinate_power_denominator (cover : CoversPuncture Z)
    (graded : ∀ f ∈ Z, ∀ n, weightedHomogeneousComponent cylinderWeight n f ∈ Z)
    {a : K} (reg : ∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) (i : Fin 17) :
    ∃ n : ℕ, X i ^ n ∈ Ideal.span (homogeneousDenominators G a) := by
  let J := Ideal.span (homogeneousDenominators G a)
  have mem : X i ∈ vanishingIdeal (zeroLocus J) := by
    intro x hx
    by_cases nz : x = 0
    · simp [nz]
    have hit : x ∈ zeroLocus Z := by
      intro f hf
      have decomp := sum_weightedHomogeneousComponent cylinderWeight f
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := cylinderWeight) f)] at decomp
      rw [← decomp,map_sum]
      apply Finset.sum_eq_zero
      intro n _
      apply hx _ (Ideal.subset_span _)
      exact ⟨n,0,weightedHomogeneousComponent_isWeightedHomogeneous n f,
        isWeightedHomogeneous_zero ..,by
          rw [show G.φ _ = 0 from G.point.hit (graded f hf n),mul_zero,map_zero]⟩
    obtain ⟨y,t,h⟩ := cover x hit nz
    obtain ⟨d,hd,nd⟩ := denominator_at_reading G h (reg y)
    exact (nd (hx d (Ideal.subset_span hd))).elim
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  exact mem

end Ericksen.AppendixJ
