import Ericksen.QuotientBalance

namespace Ericksen.Phase
open Matrix Ericksen.Local Ericksen.Frame
noncomputable section

def OrbitSection.axes (s : OrbitSection) (x : P) : Mat :=
  Matrix.transpose (Matrix.of ![s.tangent 0 x,s.tangent 1 x,s.velocity x])

private lemma axes_column (s : OrbitSection) (x : P) (i : Fin 3) :
    (s.axes x).transpose i=![s.tangent 0 x,s.tangent 1 x,s.velocity x] i := rfl

def orbitGram (K : Sym) (U : ℝ) (α : P) : Mat := !![
  K 0+U*α 0^2, K 1+U*α 0*α 1, U*α 0;
  K 1+U*α 0*α 1, K 2+U*α 1^2, U*α 1;
  U*α 0, U*α 1, U]

theorem axes_det (s : OrbitSection) (x : P) : (s.axes x).det=s.density x := by
  simp [OrbitSection.axes,OrbitSection.density,det_fin_three,crossProduct,dot,Fin.sum_univ_three]; ring

theorem axes_gram (s : OrbitSection) (x : P) (nz : s.speed x≠0) :
    (s.axes x).transpose*s.axes x=orbitGram (s.metric x) (s.speed x) (s.connection x) := by
  have e (i j : Fin 3) : ((s.axes x).transpose*s.axes x) i j =
      dot ((s.axes x).transpose i) ((s.axes x).transpose j) := rfl
  have rev (v w : V) : dot v w=dot w v := by simp [dot,mul_comm]
  ext i j
  rw [e]
  fin_cases i <;> fin_cases j <;>
    simp [axes_column,orbitGram,OrbitSection.metric,OrbitSection.connection,OrbitSection.gramEntry,
      OrbitSection.mixed,Matrix.cons_val,Fin.succ]
  all_goals try rw [rev (s.tangent 0 x) (s.velocity x)]
  all_goals try rw [rev (s.tangent 1 x) (s.velocity x)]
  all_goals try rw [rev (s.tangent 1 x) (s.tangent 0 x)]
  all_goals first | rfl | (field_simp [nz] <;> ring)

/-- Solves the horizontal components after testing a vector with the two
section tangents and the orbit tangent. Subtracting α times the orbit row
retains the target connection minus the source connection. -/
theorem horizontal_components (K : Sym) (U V μ : ℝ) (α β : P) (w : Ericksen.Local.V)
    (det : discr K≠0) (tested : (orbitGram K U α).mulVec w = ![μ*V*β 0,μ*V*β 1,μ*V]) (i : Fin 2) :
    w i.castSucc = symRows (fluxSymbol μ V K) i 0*(β 0-α 0) + symRows (fluxSymbol μ V K) i 1*(β 1-α 1) := by
  have h₀ := congrFun tested 0; have h₁ := congrFun tested 1; have h₂ := congrFun tested 2
  simp [orbitGram,mulVec,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  have f : K 0*w 0+K 1*w 1=μ*V*(β 0-α 0) := by linear_combination h₀ - α 0*h₂
  have g : K 1*w 0+K 2*w 1=μ*V*(β 1-α 1) := by linear_combination h₁ - α 1*h₂
  have v0 : w 0 * discr K = μ*V*(K 2*(β 0-α 0)-K 1*(β 1-α 1)) := by
    unfold discr; linear_combination K 2*f-K 1*g
  have v1 : w 1 * discr K = μ*V*(K 0*(β 1-α 1)-K 1*(β 0-α 0)) := by
    unfold discr; linear_combination K 0*g-K 1*f
  fin_cases i
  · change w 0=_
    rw [eq_div_iff det |>.mpr v0]
    simp [symRows,fluxSymbol,inverseForm,div_eq_mul_inv]; ring
  · change w 1=_
    rw [eq_div_iff det |>.mpr v1]
    simp [symRows,fluxSymbol,inverseForm,div_eq_mul_inv]; ring

/-- The actual cofactor-transformed flux in any adapted basis. The stress
identification is the ruler covector tested on three basis vectors. -/
theorem section_horizontal_flux (s t : OrbitSection) (x : P) (v : V)
    (hs : s.speed x≠0) (ht : t.speed x≠0) (det : discr (s.metric x)≠0)
    (metric_test : (s.axes x).transpose.mulVec v=(t.axes x).transpose.mulVec (t.velocity x)) (i : Fin 2) :
    ((s.axes x).adjugate.mulVec v) i.castSucc =
      symRows (fluxSymbol (s.density x) (t.speed x) (s.metric x)) i 0*(t.connection x 0-s.connection x 0) +
      symRows (fluxSymbol (s.density x) (t.speed x) (s.metric x)) i 1*(t.connection x 1-s.connection x 1) := by
  apply horizontal_components _ _ _ _ _ _ _ det
  rw [← axes_gram s x hs,Matrix.mulVec_mulVec, Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one,smul_mulVec_assoc,metric_test,axes_det]
  have T (i : Fin 3) : (t.axes x).transpose.mulVec (t.velocity x) i =
      dot ((t.axes x).transpose i) (t.velocity x) := rfl
  have rev (v w : V) : dot v w=dot w v := by simp [dot,mul_comm]
  funext i
  fin_cases i <;> simp [Pi.smul_apply,T,axes_column,OrbitSection.connection,OrbitSection.mixed,
    Matrix.cons_val,Fin.succ]
  all_goals try rw [rev (t.tangent _ x) (t.velocity x)]
  all_goals first | exact Or.inl rfl | (field_simp [ht]; ring)

end
end Ericksen.Phase
