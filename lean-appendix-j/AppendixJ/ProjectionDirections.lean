import AppendixJ.ProjectionTrace

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

variable {S : ScaleAtlas K X m} {C : ScaleCharts S}
variable [Algebra ℂ K] {E : Type} [Field E] [Algebra ℂ E] [Algebra E K] [IsScalarTower ℂ E K]
  {t : Fin m → E}

/-- A derivation vanishing on all projection coordinates vanishes
on the rational field they generate. -/
theorem derivation_coordinates (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤)
    (D : Derivation ℂ K K) (h : ∀ i, D (algebraMap E K (t i)) = 0) (a : E) :
    D (algebraMap E K a) = 0 := by
  have mem : a ∈ IntermediateField.adjoin ℂ (Set.range t) := by rw [gen]; trivial
  induction mem using IntermediateField.adjoin_induction ℂ with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | algebraMap x =>
    rw [← IsScalarTower.algebraMap_apply ℂ E K,D.map_algebraMap]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | inv x _ hx => rw [map_inv₀,D.leibniz_inv,hx,smul_zero]
  | mul x y _ _ hx hy => rw [map_mul,D.leibniz,hx,hy,smul_zero,smul_zero,zero_add]

omit [Algebra ℂ E] [IsScalarTower ℂ E K] in
theorem derivation_polynomial (D : Derivation ℂ K K)
    (h : ∀ a : E, D (algebraMap E K a) = 0) (x : K) (p : Polynomial E) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C,h,Polynomial.derivative_C,map_zero,zero_mul]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,
      map_add,map_mul (Polynomial.aeval x),
      map_mul (Polynomial.aeval x) (Polynomial.derivative _) Polynomial.X,Polynomial.aeval_X,
      D.leibniz,ih]
    simp only [smul_eq_mul]
    ring

variable [FiniteDimensional E K]

/-- Characteristic zero makes the minimal polynomial separable. -/
theorem finite_derivation_zero (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤)
    (D : Derivation ℂ K K) (h : ∀ i, D (algebraMap E K (t i)) = 0) (x : K) : D x = 0 := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  have sep := Algebra.IsSeparable.isSeparable E x
  have e := derivation_polynomial D (derivation_coordinates gen D h) x (minpoly E x)
  rw [minpoly.aeval,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (sep.aeval_derivative_ne_zero (minpoly.aeval E x))

theorem direction_apply (Δ : I → Derivation ℂ K K) (v : W) (x : K) (s : Finset I) :
    (∑ i ∈ s, v i • Δ i) x = ∑ i ∈ s, v i * Δ i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Derivation.add_apply,ih,
      Derivation.smul_apply,smul_eq_mul]

/-- The rational differential basis sees all directions. -/
theorem logarithmic_kernel (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤)
    (Δ : I → Derivation ℂ K K) (x : I → K)
    (dual : ∀ i j, Δ j (x i) = (Pi.single i 1 : Fin m → K) j)
    (v : W) (zero : ∀ i, ∑ j, v j * Δ j (algebraMap E K (t i)) = 0) : v = 0 := by
  let D := ∑ i, v i • Δ i
  have h (i : I) : D (algebraMap E K (t i)) = 0 := (direction_apply Δ v _ _).trans (zero i)
  funext i
  have e := finite_derivation_zero gen D h (x i)
  simp only [D,direction_apply,dual,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  exact e

def LogarithmicCoordinates (C : ScaleCharts S) (t : I → E)
    (Δ : I → Derivation ℂ K K) : Prop :=
  ∀ i j, (C.γ 0 - C.γ i.succ) j * algebraMap E K (t i) = Δ j (algebraMap E K (t i))

theorem logVolume_nonzero (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤)
    (Δ : I → Derivation ℂ K K) (x : I → K)
    (dual : ∀ i j, Δ j (x i) = (Pi.single i 1 : Fin m → K) j)
    (logrow : LogarithmicCoordinates C t Δ) : C.logVolume ≠ 0 := by
  let A : Matrix I I K := Matrix.of (fun i => C.γ 0 - C.γ i.succ)
  have inj : Function.Injective A.mulVec := by
    intro v w eq
    apply sub_eq_zero.mp
    apply logarithmic_kernel gen Δ x dual
    intro i
    have zero : A *ᵥ (v-w) = 0 := by rw [mulVec_sub,eq,sub_self]
    have z : ∑ j, (C.γ 0 - C.γ i.succ) j * (v-w) j = 0 := congrFun zero i
    have step := congrArg (fun b => b * algebraMap E K (t i)) z
    simp only [Finset.sum_mul,zero_mul] at step
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) step
    rw [← logrow i j]
    ring
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (mulVec_injective_iff_isUnit.mp inj)).ne_zero

end Ericksen.AppendixJ
