import AppendixJ.MovingSkew

namespace Ericksen.AppendixJ
open Matrix

variable {K : Type*} [Field K] [CharZero K]
variable {d : Fin 3 → K} {G A : Matrix (Fin 3) (Fin 3) K} {m : K}

/-- Under the diagonal identification, the covariant parameter of A
is d*w. The angular vector w has eigenvalue m even when w is null. -/
theorem angular_eigenvector (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G)
    (ha : RulerSkew d A) (nz : A ≠ 0) (comm : G*A-A*G = m • A) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ G *ᵥ w = m • w := by
  obtain ⟨g,rfl⟩ := skew_rotor hd hg
  obtain ⟨a,rfl⟩ := skew_rotor hd ha
  let w := fun i => a i / d i
  have eq : a = d*w := by
    funext i
    simp only [w,Pi.mul_apply]; field_simp [hd]
  refine ⟨w,?_,?_⟩
  · intro z
    apply nz
    rw [eq,z,mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotor]
  rw [eq,rotor_commutator,← rotor_smul] at comm
  have same := rotor_injective hd comm
  funext i
  apply mul_left_cancel₀ (hd i)
  exact (congrFun same i).trans (show m*(d i*w i) = d i*(m*w i) by ring)

/-- The commutator fixes the cubic of G and every shifted determinant. -/
theorem moving_spectrum (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G)
    (ha : RulerSkew d A) (nz : A ≠ 0) (ne : m ≠ 0) (comm : G*A-A*G = m • A) :
    G * (G * G) = (m^2) • G ∧
    ∀ z : K, (G - z • (1 : Matrix (Fin 3) (Fin 3) K)).det = -z*(z^2-m^2) := by
  obtain ⟨w,nw,ev⟩ := angular_eigenvector hd hg ha nz comm
  obtain ⟨g,rfl⟩ := skew_rotor hd hg
  have cub := rotor_cubic d g
  have act := congrArg (fun M => M *ᵥ w) cub
  simp only [← mulVec_mulVec,ev,mulVec_smul,smul_mulVec_assoc,smul_smul] at act
  have scal : m*(m*m) = -rotorSquare d g * m := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (show (m*(m*m) - -rotorSquare d g * m) • w = 0 by
      rw [sub_smul,sub_eq_zero]; simpa [mul_assoc] using act)).resolve_right nw
  have q : -rotorSquare d g = m^2 := by
    apply mul_right_cancel₀ ne
    linear_combination -scal
  refine ⟨q ▸ cub,fun z => ?_⟩
  rw [rotor_determinant,← q]
  ring

theorem moving_determinants (hd : ∀ i, d i ≠ 0) (hg : RulerSkew d G)
    (ha : RulerSkew d A) (nz : A ≠ 0) {r : K} (ne : r-1 ≠ 0)
    (comm : G*A-A*G = (r-1) • A) :
    (G-1).det = r*(r-2) ∧ (G-1-(r-1) • (1 : Matrix (Fin 3) (Fin 3) K)).det = -r*(2*r-1) := by
  have spec := (moving_spectrum hd hg ha nz ne comm).2
  constructor
  · simpa only [one_smul] using (spec 1).trans (show -(1:K)*(1^2-(r-1)^2) = r*(r-2) by ring)
  · have e : G-1-(r-1) • (1 : Matrix (Fin 3) (Fin 3) K) = G-r • 1 := by
      rw [sub_smul,one_smul]; abel
    rw [e,spec]
    ring

end Ericksen.AppendixJ
