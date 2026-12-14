import Ericksen.ReferenceNeoHookeanPressure

namespace Ericksen.Variable
open Set Filter Topology Polynomial Ericksen.Local
noncomputable section

/-- A polynomial identity measured on the germ of a scalar with a
nonzero directional derivative holds on the whole real line. The tested
values may lie entirely on one side of a nonphysical pole. -/
theorem polynomial_of_regular_reading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E→ℝ} {x w : E} (ct : ContinuousAt f x) (active : fderiv ℝ f x w≠0) (P : ℝ[X])
    (van : ∀ᶠ y in 𝓝 x,P.eval (f y)=0) : P=0 := by
  by_contra nz
  let S:={z : ℝ | P.IsRoot z} \ {f x}
  have finite : S.Finite:=(finite_setOf_isRoot nz).subset Set.diff_subset
  have away : Sᶜ ∈ 𝓝 (f x):=finite.isClosed.isOpen_compl.mem_nhds (by simp [S])
  have eq : f =ᶠ[𝓝 x] fun _=>f x:=(van.and (ct.eventually away)).mono fun y h=>by
    by_contra diff
    exact h.2 ⟨h.1,diff⟩
  exact active ((DFunLike.congr_fun eq.fderiv_eq w).trans (by simp))

/-- The planar reference orbit in B.16 is impossible on a regular
radial germ. Eliminating the positive repeated stretch gives a cubic
identity whose constant coefficient is the cube of the orbit determinant. -/
theorem plane_trace_obstruction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z u : E→ℝ} {x w : E} {D H J : ℝ} (pos : 0<D) (ct : ContinuousAt z x)
    (active : fderiv ℝ z x w≠0)
    (laws : ∀ᶠ y in 𝓝 x,0<z y ∧ 0<u y ∧ z y*u y=D ∧ H/z y+J=(u y)⁻¹+(u y)^2) : False := by
  let P : ℝ[X]:=C D*X*(C H+C J*X)-X^3-C (D^3)
  have zero:=polynomial_of_regular_reading ct active P (by
    filter_upwards [laws] with y ⟨zz,uu,prod,tr⟩
    have val : u y=D/z y:=(eq_div_iff zz.ne').mpr ((mul_comm ..).trans prod)
    rw [val] at tr;field_simp [zz.ne',pos.ne'] at tr
    simp [P];apply mul_right_cancel₀ zz.ne';linear_combination tr)
  have ev:=congrArg (Polynomial.eval (0:ℝ)) zero
  simp [P] at ev
  exact pos.ne' ev

/-- The cylindrical reference orbit in B.16 forces zero radial
integration constant. The proof evaluates the cleared identity at
the algebraic pole and uses only regular positive radii on the germ. -/
theorem cylinder_trace_obstruction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E→ℝ} {x w : E} {A c k d a b : ℝ} (nz : A≠0) (ct : ContinuousAt z x)
    (active : fderiv ℝ z x w≠0)
    (laws : ∀ᶠ y in 𝓝 x,let Z:=z y;let R:=A*Z+c;let J:=A^2*Z/R
      0<Z ∧ 0<R ∧ (k^2*R+a^2)/Z+d^2*R+b^2=J+(J⁻¹)^2) : c=0 := by
  let R : ℝ[X]:=C A*X+C c
  let P : ℝ[X]:=C (A^4)*X*R*(C (k^2)*R+C (a^2)+X*(C (d^2)*R+C (b^2)))-C (A^6)*X^3-R^3
  have zero:=polynomial_of_regular_reading ct active P (by
    filter_upwards [laws] with y ⟨pz,pr,h⟩
    simp only [P,R,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    field_simp [nz,pz.ne',pr.ne'] at h
    apply mul_right_cancel₀ pz.ne';linear_combination h)
  have root : A*(-c/A)+c=0:=by field_simp;ring
  have ev:=congrArg (Polynomial.eval (-c/A)) zero
  simp [P,R,root] at ev
  rcases ev with h|h <;> simp_all

end
end Ericksen.Variable
