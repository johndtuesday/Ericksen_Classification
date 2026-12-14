import AppendixJ.MovingSpectrum

namespace Ericksen.AppendixJ
open Matrix
variable {K : Type*} [Field K] [CharZero K]
variable {d p v : Fin 3 → K} {G A : Matrix (Fin 3) (Fin 3) K} {r : K}

structure CenterRate (r : K) : Prop where
  angular : r-1 ≠ 0
  proper : r*(r-2) ≠ 0
  shifted : -r*(2*r-1) ≠ 0

/-- The polynomial formula is used even in charts in which the
angular vector specializes to zero. Only the scalar denominator enters. -/
def centerFormula (r : K) (G : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K) : Fin 3 → K :=
  (r*(r-2))⁻¹ • (G *ᵥ (G *ᵥ p) + G *ᵥ p + (1-(r-1)^2) • p)

omit [CharZero K] in
theorem center_formula_solves (rate : CenterRate r) (p : Fin 3 → K)
    (cub : G * (G * G) = ((r-1)^2) • G) :
    (G-1) *ᵥ centerFormula r G p = p := by
  have h : G *ᵥ (G *ᵥ (G *ᵥ p)) = ((r-1)^2) • (G *ᵥ p) := by
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,cub,smul_mulVec_assoc]
  rw [centerFormula,mulVec_smul,inv_smul_eq_iff₀ rate.proper,sub_mulVec,one_mulVec,
    mulVec_add,mulVec_add,mulVec_smul,h]
  module

/-- The two affine motions fix the same center, with displacement
measured from that center to the point of evaluation. -/
theorem moving_shared_center (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G)
    (ha : RulerSkew d A) (nz : A ≠ 0) (rate : CenterRate r)
    (comm : G*A-A*G = (r-1) • A) (tr : G *ᵥ v = r • v + A *ᵥ p) :
    (G-1) *ᵥ centerFormula r G p = p ∧ A *ᵥ centerFormula r G p = v := by
  have H := center_formula_solves rate p (moving_spectrum hd hg ha nz rate.angular comm).1
  have eq := (moving_determinants hd hg ha nz rate.angular comm).2
  have inj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (eq.symm ▸ rate.shifted)))
  refine ⟨H,inj ?_⟩
  let y := centerFormula r G p
  have t : G *ᵥ y - y = p := by simpa only [sub_mulVec,one_mulVec] using H
  have u : G *ᵥ (A *ᵥ y) - A *ᵥ (G *ᵥ y) = (r-1) • (A *ᵥ y) := by
    rw [mulVec_mulVec,mulVec_mulVec,← sub_mulVec,comm,smul_mulVec_assoc]
  rw [sub_eq_iff_eq_add.mp t,mulVec_add] at u
  change (G-1-(r-1) • (1 : Matrix (Fin 3) (Fin 3) K)) *ᵥ (A *ᵥ y) = _
  simp only [sub_mulVec,one_mulVec,smul_mulVec_assoc,tr]
  rw [sub_eq_iff_eq_add.mp u]
  module

omit [CharZero K] in
theorem RulerSkew.shift (hg : RulerSkew d G) (ha : RulerSkew d A) (t : K) :
    RulerSkew d (G+t • A) := by
  intro i j
  simp only [add_apply,smul_apply,smul_eq_mul]
  linear_combination hg i j + t * ha i j

/-- Independence for every change of lift. Neither invertibility nor
a second center is assumed for the changed motion. -/
theorem center_formula_shift (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G)
    (ha : RulerSkew d A) (nz : A ≠ 0) (rate : CenterRate r)
    (comm : G*A-A*G = (r-1) • A) (tr : G *ᵥ v = r • v + A *ᵥ p) (t : K) :
    centerFormula r (G+t • A) (p+t • v) = centerFormula r G p := by
  obtain ⟨h,k⟩ := moving_shared_center hd hg ha nz rate comm tr
  have c : (G+t • A)*A-A*(G+t • A) = (r-1) • A := by
    rw [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,← comm]
    abel
  have g := hg.shift ha t
  have eq := (moving_determinants hd g ha nz rate.angular c).1
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (eq.symm ▸ rate.proper)))
  rw [center_formula_solves rate _ (moving_spectrum hd g ha nz rate.angular c).1,
    show G+t • A-1 = G-1+t • A by abel, add_mulVec,h,smul_mulVec_assoc,k]

end Ericksen.AppendixJ
