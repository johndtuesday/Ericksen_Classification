import AppendixJ.FlagSystems

namespace Ericksen.AppendixJ
set_option maxHeartbeats 1400000
open MvPolynomial Module
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  (G : GenericSlice K Z) {a v p q : Fin 3 → K}

theorem kernel_twist {n : ℕ} (j : ℕ)
    (lift : ∀ i, gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) :
    twistSpace G (motionSpace a) (n+1) (j+1) ≤
      (kernelTest v 1).lifts (twistSpace G (motionSpace a) n j) := by
  unfold twistSpace
  rw [pow_succ',← mul_assoc]
  exact le_trans (Submodule.mul_le_mul_left (kernel_span _ _ v a lift))
    (TwistSystem.lifts_mul _ _ _)

theorem dilation_twist {n : ℕ} (j : ℕ)
    (lift : gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) :
    twistSpace G (motionSpace a) n j ≤
      (dilationTest v p).lifts (twistSpace G (motionSpace a) (n+1) j) := by
  exact le_trans (Submodule.mul_le_mul_left lift) (TwistSystem.lifts_mul _ _ _)

/-- The dual flag gives three independent contributions. The scale
twist decreases by one, the motion twist decreases by one, and
the determinant contribution increases both indices by one. -/
theorem flag_grid (hv : v ⬝ᵥ a = 0) (hp : p ⬝ᵥ a = 0) (hq : q ⬝ᵥ a = 1)
    (N : ℕ) (vertical : ∀ n ≥ N,
      gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1)))
    (kernel : ∀ n ≥ N, ∀ i,
      gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) :
    GridBound (twistSize G (motionSpace a) N) := by
  intro n j
  let S := twistSpace G (motionSpace a)
  have t : S (N+n+2) (j+2) ≤ (kernelTest v 1).lifts (S (N+n+1) (j+1)) :=
    kernel_twist G (j+1) (kernel (N+n+1) (by omega))
  have u : S (N+n) (j+1) ≤ (dilationTest v p).lifts (S (N+n+1) (j+1)) :=
    dilation_twist G (j+1) (vertical (N+n) (by omega))
  have w : S (N+n+1) j * motionSpace a ≤ S (N+n+1) (j+1) := by
    unfold S twistSpace
    rw [pow_succ,mul_assoc]
  have fin : (S (N+n+1) (j+1)).FG :=
    Module.Finite.iff_fg.mp (twistSpace_finite G _ (motionSpace_finite a) _ _)
  have h := twist_dimension (S (N+n+1) (j+1)) (S (N+n+2) (j+2)) (S (N+n) (j+1)) (S (N+n+1) j) fin v p q
    (fun _ ht => (kernel_image _ v).mp (t ht)) (fun _ ht => u ht) (motion_lift hv hp hq w)
  unfold twistSize
  rw [← Nat.add_assoc N n 2,← Nat.add_assoc N n 1]
  exact_mod_cast h

end Ericksen.AppendixJ
