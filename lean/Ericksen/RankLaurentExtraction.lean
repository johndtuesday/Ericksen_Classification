import Ericksen.PressureCoefficientCertificate
import Ericksen.ClearedPressureIdentities

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Polynomial PressureExpr
open scoped Polynomial

/-- The quadratic Laurent test after clearing 4u² times the cube of the Cramer
denominator. Subtracting its first relative denominator coefficient removes
the contribution of the lower Bochner column. -/
theorem spherical_bochner_coefficient (L K p q : ℝ) :
    let e:=pressureBochner L K p q
    let d₁ : ℝ[X]:=16*(C K-2*C L*X+3*X^2)
    (pressureColumn e 3-d₁*pressureColumn e 2).coeff 4= -2304*(K*p^2+2*L*p*q+3*q^2) := by
  intro e d₁
  change (pressureColumn (pressureBochner L K p q) 3-d₁*pressureColumn (pressureBochner L K p q) 2).coeff 4=_
  have low (v : ℝ) : (d₁*(C v*X^2)).coeff 4=48*v := by
    have normal : d₁*(C v*X^2)=C (16*K*v)*X^2+C (-32*L*v)*X^3+C (48*v)*X^4:=by
      dsimp only [d₁];simp only [map_mul,map_ofNat,map_neg];ring
    rw [normal];simp only [coeff_add,coeff_C_mul_X_pow];norm_num
  rw [certified_bochner_column3,certified_bochner_column2,coeff_sub,low]
  simp only [coeff_add,coeff_C_mul_X_pow];norm_num;ring

/-- The cubic-u coefficient of the cleared commutator at order z³.
Its factor 192 includes the signed leading shear and the manuscript normalization. -/
theorem spherical_commutator_coefficient (L K p q : ℝ) :
    (pressureColumn (pressureComm L K p q) 3).coeff 3=
      192*(3*(K*p^2+2*L*p*q+3*q^2)+10*((L*K-9)*p+2*(L^2-3*K)*q)) := by
  rw [certified_comm_column3,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  norm_num;ring

/-- The open rank-two rational compatibility identities force both Laurent
coefficient consequences for arbitrary real trace and pressure constants. -/
theorem rank_coefficient_extraction (L K S U : ℝ) (W : Set (ℝ × ℝ))
    (op : IsOpen W) (ne : W.Nonempty) (reg : W⊆regularRankValues L K)
    (eq : ∀ z∈W,sphereRankCompatibility L K S U z.1 z.2) :
    let p:=S-2*L;let q:=U-2*K
    K*p^2+2*L*p*q+3*q^2=0 ∧ (L*K-9)*p+2*(L^2-3*K)*q=0 := by
  intro p q
  have h:=pressure_polynomials_zero L K p q op ne reg (by simpa [p,q] using eq)
  have a:=spherical_commutator_coefficient L K p q
  have b:=spherical_bochner_coefficient L K p q
  dsimp only at b
  rw [pressure_column_zero h.1,coeff_zero] at a
  rw [pressure_column_zero h.2,pressure_column_zero h.2,mul_zero,sub_zero,coeff_zero] at b
  constructor <;> linarith

end
end Ericksen.Plane.Dilation
