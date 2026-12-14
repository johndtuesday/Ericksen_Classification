import Ericksen.NeoHookeanInteriorData

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local
noncomputable section

/-- The complex spatial invariant-gradient reading in a principal frame. -/
def complexReading (s t : V) (i : Fin 3) : ℂ := (s i : ℂ)+Complex.I*(t i : ℂ)

/-- The real and imaginary gradients of the centered cubic test in Theorem
9.4 lie in one real eigenspace. The normal need not be simple and either
gradient, or both, may vanish. -/
theorem cubic_test_common_eigenspace (d s t : V)
    (test : ∀ i j : Fin 3,((d j : ℂ)-d i)*(1+Complex.I/((d i : ℂ)*d j))*
      complexReading s t i*complexReading s t j=0) :
    ∃ k : Fin 3,∀ i : Fin 3,d i≠d k → s i=0 ∧ t i=0 := by
  have zero (i : Fin 3) (h : complexReading s t i=0) : s i=0 ∧ t i=0:=by
    exact ⟨by simpa [complexReading] using congrArg Complex.re h,by simpa [complexReading] using congrArg Complex.im h⟩
  by_cases all : ∀ i,complexReading s t i=0
  · exact ⟨0,fun i _=>zero i (all i)⟩
  push_neg at all
  obtain ⟨k,live⟩:=all
  refine ⟨k,fun i diff=>zero i ?_⟩
  have nz : (1:ℂ)+Complex.I/((d k : ℂ)*d i)≠0:=by
    intro e
    have r:=congrArg Complex.re e
    simp [div_eq_mul_inv,Complex.inv_re,Complex.inv_im] at r
  have nd : (d i : ℂ)-(d k : ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast diff)
  exact (mul_eq_zero.mp (test k i)).resolve_left (mul_ne_zero (mul_ne_zero nd nz) live)

/-- The two centered quadratic rows force both tangential forces to
vanish on a regular invariant level, even if one slope vanishes. -/
theorem quadratic_tests_tangent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s t : ℝ} (reg : s≠0 ∨ t≠0) {F G : E}
    (p : s • F+t • G=0) (q : t • F-s • G=0) : F=0 ∧ G=0 := by
  have nz : s^2+t^2≠0:=by rcases reg with e|e <;> nlinarith [sq_nonneg s,sq_nonneg t,sq_pos_of_ne_zero e]
  have fc : (s^2+t^2) • F=0:=calc
    _=s • (s • F+t • G)+t • (t • F-s • G):=by simp only [smul_add,smul_sub,smul_smul,add_smul,pow_two];rw [mul_comm t s];abel
    _=0:=by rw [p,q];simp
  have gc : (s^2+t^2) • G=0:=calc
    _=t • (s • F+t • G)-s • (t • F-s • G):=by simp only [smul_add,smul_sub,smul_smul,add_smul,pow_two];rw [mul_comm t s];abel
    _=0:=by rw [p,q];simp
  exact ⟨(smul_eq_zero.mp fc).resolve_left nz,(smul_eq_zero.mp gc).resolve_left nz⟩

end
end Ericksen.Variable
