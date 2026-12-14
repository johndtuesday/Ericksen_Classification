import AppendixJ.TangentEquations
import AppendixJ.RationalDerivative
import AppendixJ.TangentImmersion

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  (φ : P →ₐ[ℂ] K) (v : Fin 17 → K)

noncomputable def readingSlope (p : P) : K := ∑ i, φ (pderiv i p) * v i

theorem readingSlope_X (i : Fin 17) : readingSlope φ v (X i) = v i := by
  simp [readingSlope,pderiv_X,Pi.single_apply,apply_ite φ]

theorem readingSlope_C (c : ℂ) : readingSlope φ v (C c) = 0 := by
  simp [readingSlope,pderiv_C]

theorem readingSlope_add (f g : P) :
    readingSlope φ v (f+g) = readingSlope φ v f + readingSlope φ v g := by
  simp [readingSlope,add_mul,Finset.sum_add_distrib]

theorem readingSlope_mul (f g : P) :
    readingSlope φ v (f*g) = φ f * readingSlope φ v g + φ g * readingSlope φ v f := by
  simp only [readingSlope,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem extend_reading_slope (gen : PolynomialFractions φ)
    (zero : ∀ f, φ f = 0 → readingSlope φ v f = 0) :
    ∃ δ : Derivation ℂ K K, ∀ i, δ (φ (X i)) = v i := by
  let L : PointDifferential φ := ⟨readingSlope φ v,readingSlope_add φ v,
    readingSlope_mul φ v,readingSlope_C φ v,zero⟩
  obtain ⟨δ,h⟩ := L.extend gen
  exact ⟨δ,fun i => (h _).trans (readingSlope_X φ v i)⟩

variable (G : GenericSlice K Z)

theorem slope_pivot_power (piv : v G.p = 0) (n : ℕ) :
    readingSlope G.φ v (X G.p ^ n) = 0 := by
  induction n with
  | zero => simp [readingSlope,pderiv_one]
  | succ n h => rw [pow_succ,readingSlope_mul,h,readingSlope_X,piv,mul_zero,mul_zero,add_zero]

/-- Homogenization in X p leaves both the value and the directional
derivative unchanged if the vector belongs to the normalized slice. -/
theorem homogeneous_lift_of_direction (piv : v G.p = 0) (f : P) :
    ∃ (n : ℕ) (h : P), G.φ h = G.φ f ∧ readingSlope G.φ v h = readingSlope G.φ v f ∧
      ∀ u, orbitEval G.φ u h = u ^ n * G.φ f := by
  have one : G.φ (X G.p) = 1 := G.point.one
  have scale (u : K) : orbitEval G.φ u (X G.p) = u := by
    rw [orbit_variable,G.point.weight,pow_one,one,mul_one]
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,rfl,rfl,fun u => ?_⟩
    rw [pow_zero,one_mul]
    exact ((orbitEval G.φ u).commutes c).trans (G.φ.commutes c).symm
  | add f g hf hg =>
    obtain ⟨m,h,hv,hd,hu⟩ := hf
    obtain ⟨n,k,kv,kd,ku⟩ := hg
    refine ⟨m+n,h * X G.p ^ n + k * X G.p ^ m,by simp [hv,kv,one],?_,?_⟩
    · simp only [readingSlope_add,readingSlope_mul,slope_pivot_power v G piv,hd,kd,
        map_pow,one,one_pow,mul_zero,one_mul,zero_add]
    · intro u
      rw [map_add,map_mul,map_mul,map_pow,map_pow,scale,hu,ku,pow_add,map_add]
      ring
  | mul_X f i hf =>
    obtain ⟨n,h,hv,hd,hu⟩ := hf
    refine ⟨n+cylinderWeight i,h*X i,by rw [map_mul,hv,map_mul],?_,?_⟩
    · rw [readingSlope_mul,hd,hv,readingSlope_mul]
    · intro u
      rw [map_mul,hu,orbit_variable,map_mul,pow_add]
      ring

variable (C : ConeDifferential Z B)

theorem slice_direction_vanishes (tan : C.jac G.φ.toRingHom *ᵥ v = 0) (piv : v G.p = 0)
    (f : P) (hf : G.φ f = 0) : readingSlope G.φ v f = 0 := by
  obtain ⟨n,h,_,hd,hu⟩ := homogeneous_lift_of_direction v G piv f
  have z := (G.dense h).2 (fun u _ => by rw [hu,hf,mul_zero])
  rw [← hd]
  exact tangent_all_equations C G.φ G.point.hit v tan z

/-- Every tangent vector of the generic normalized slice differentiates
the entire field. The proof does not require a smoothness hypothesis. -/
theorem slice_direction_extends (gen : PolynomialFractions G.φ)
    (tan : C.jac G.φ.toRingHom *ᵥ v = 0) (piv : v G.p = 0) :
    ∃ δ : Derivation ℂ K K, ∀ i, δ (G.φ (X i)) = v i :=
  extend_reading_slope G.φ v gen (slice_direction_vanishes v G C tan piv)

theorem slice_basis_derivations (gen : PolynomialFractions G.φ)
    (T : TangentFrame C G.φ.toRingHom G.p) :
    ∃ D : Fin C.dim → Derivation ℂ K K, ∀ i n, D i (G.φ (X n)) = T.H n i := by
  choose D h using fun i => slice_direction_extends (T.H.col i) G C gen (T.tan i) (T.pivot i)
  exact ⟨D,h⟩

end Ericksen.AppendixJ
