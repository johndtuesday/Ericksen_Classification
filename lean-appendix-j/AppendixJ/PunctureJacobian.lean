import AppendixJ.StateDerivations

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
set_option maxHeartbeats 1600000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  {r : ℕ} (f : Fin r → P) (gen : Ideal.span (Set.range f) = Z)
include gen

theorem relation_kernel : Ideal.span (Set.range f) = RingHom.ker (Ideal.Quotient.mkₐ ℂ Z) := by
  rw [gen]
  ext p
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem PreservesEquations.tangency (h : PreservesEquations (stateDeriv B) Z)
    (i : Fin r) (j : Option (Fin 3)) :
    (relationRows f * withEuler B eulerRows) i j ∈ Z :=
  Ideal.Quotient.eq_zero_iff_mem.mp (cone_tangent (Ideal.Quotient.mkₐ ℂ Z) f
    (relation_kernel f gen) h.induced h.coordinate i j)

theorem PreservesEquations.jacobian_ideals (h : PreservesEquations (stateDeriv B) Z)
    (k : ℕ) : PreservesEquations h.induced
      (minorIdeal ((relationRows f).map (Ideal.Quotient.mkₐ ℂ Z)) k) := by
  intro j _ hp
  exact jacobian_minor_stable (Ideal.Quotient.mkₐ ℂ Z) f (relation_kernel f gen)
    (h.induced j) (fun i => withEuler B eulerRows i j) (fun i => h.coordinate i j) k hp

theorem MinimalPuncture.jacobian_rank (M : MinimalPuncture (stateDeriv B) Z)
    {x y : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0)
    (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) :
    ((relationRows f).map (eval x)).rank = ((relationRows f).map (eval y)).rank :=
  M.rank_constant _ (M.stable.jacobian_ideals f gen) hx nx hy ny

omit gen in
/-- Choose generators only after selecting the minimal family. No bound
on their number or a priori choice of a nonsingular point is needed. -/
theorem MinimalPuncture.equations (M : MinimalPuncture (stateDeriv B) Z) :
    Nonempty (ConeDifferential Z B) := by
  obtain ⟨m,g,hg⟩ := finite_equations Z
  obtain ⟨x,hx,nx⟩ := M.meets
  exact ⟨m,g,hg,((relationRows g).map (eval x)).rank,
    fun _ hy ny => M.jacobian_rank g hg hy ny hx nx,M.stable.tangency g hg⟩

end Ericksen.AppendixJ
