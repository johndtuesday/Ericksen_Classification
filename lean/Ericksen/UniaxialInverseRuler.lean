import Ericksen.UniaxialSpectralDirector
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

private theorem double_diagonal_split (m s : ℝ) (U : Mat) (ort : U.transpose*U=1) :
    BlockStress.conjugate U (diagonal ![m,m,s]) =
      m • (1:Mat)+(s-m) • vecMulVec (fun i=>U i 2) (fun i=>U i 2) := by
  have row:=mul_eq_one_comm.mp ort
  ext i j
  have eq:=congrArg (fun A : Mat=>A i j) row
  change (U*U.transpose) i j=(1:Mat) i j at eq
  simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_three] at eq
  change (BlockStress.conjugate U _ i j)=m*(1:Mat) i j+(s-m)*(U i 2*U j 2)
  rw [←eq]
  simp [BlockStress.conjugate,Matrix.mul_apply,mul_diagonal,Fin.sum_univ_three,Matrix.cons_val_two]
  ring!

/-- At a double stretch the adjugate strain uses the same line projector,
with repeated coefficient m s and simple coefficient m². -/
theorem adjugate_double_strain {A U : Mat} {m s : ℝ} (distinct : m≠s)
    (ort : U.transpose*U=1) (spec : A=BlockStress.conjugate U (diagonal ![m,m,s])) :
    A.adjugate=(m*s) • (1:Mat)+(m^2-m*s) • simpleLineProjector m s A := by
  rw [spec,BlockStress.adjugate_conj _ _ ort,simple_projector_dyad distinct ort]
  have adj : (diagonal (![m,m,s] : V)).adjugate=diagonal ![m*s,m*s,m^2] := by
    rw [adjugate_fin_three]
    ext i j;fin_cases i <;> fin_cases j <;> simp +decide [Matrix.diagonal,Matrix.cons_val_two,pow_two]
  rw [adj,double_diagonal_split _ _ _ ort]

/-- Multiplying a Cartesian development by a constant rescales its measured
pullback Gram by the square of that constant. -/
theorem scaled_development_gram {D : V → V} {y : V} (a : ℝ) (reg : DifferentiableAt ℝ D y) :
    pullMetric (fun u=>a • D u) y=a^2 • pullMetric D y := by
  have J : chartJac (fun u=>a • D u) y=a • chartJac D y := by
    ext i j;change fderiv ℝ (fun u=>a*D u i) y (basisVector j)=a*fderiv ℝ (fun u=>D u i) y (basisVector j)
    rw [((differentiableAt_pi.mp reg i).hasFDerivAt.const_mul a).fderiv];rfl
  simp only [pullMetric,J,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]

/-- Normalizing the repeated squared length gives the exact uniaxial metric
and the positive length ratio used in Lemma C.1. -/
theorem normalize_double_gram {D n : V → V} {z : V} {a b : ℝ}
    (pa : 0<a) (pb : 0<b) (distinct : a≠b) (reg : ContDiffAt ℝ 3 D z)
    (metric : ∀ᶠ y in 𝓝 z,pullMetric D y=a • (1:Mat)+(b-a) • vecMulVec (n y) (n y)) :
    let t:=Real.sqrt (b/a)
    let F:=fun y=>(Real.sqrt a)⁻¹ • D y
    0<t ∧ t≠1 ∧ ContDiffAt ℝ 3 F z ∧
      ∀ᶠ y in 𝓝 z,pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y) := by
  intro t F
  have pt:=div_pos pb pa
  have sq : t^2=b/a:=Real.sq_sqrt pt.le
  have pp : 0<t:=Real.sqrt_pos.mpr pt
  have qq : t≠1:=by intro h;rw [h,one_pow] at sq;exact distinct (by field_simp [pa.ne'] at sq;linarith)
  refine ⟨pp,qq,reg.const_smul _,?_⟩
  filter_upwards [metric,reg.eventually (by decide)] with y h s
  rw [scaled_development_gram _ (s.differentiableAt (by decide)),h,smul_add,smul_smul,smul_smul]
  have norm : (Real.sqrt a)⁻¹^2*a=1 := by rw [inv_pow,Real.sq_sqrt pa.le,inv_mul_cancel₀ pa.ne']
  have coeff : (Real.sqrt a)⁻¹^2*(b-a)=t^2-1 := by rw [inv_pow,Real.sq_sqrt pa.le,sq];field_simp [pa.ne']
  rw [norm,one_smul,coeff]

/-- Smoothness of the actual spatial left Cauchy–Green components, using
the chart and its given smooth inverse only on their open domains. -/
theorem current_strain_regular (c : Chart) {y : V} (hy : y∈c.target) (i j : Fin 3) :
    ContDiffAt ℝ 3 (fun u=>spatialB c u i j) y := by
  let X:=inverseCoord c y
  have dx : ContDiffAt ℝ ∞ (inverseCoord c) y:=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have df : ContDiffAt ℝ ∞ (placed c) X:=c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo y hy))
  have ent (q k : Fin 3) : ContDiffAt ℝ 3 (fun u=>gradient c.place (inverseCoord c u) q k) y := by
    have h:=((df.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=basisVector k))).comp y dx
    exact (contDiffAt_pi.mp h q).of_le (WithTop.coe_le_coe.mpr (show (3 : ℕ∞) ≤ ⊤ from le_top))
  change ContDiffAt ℝ 3 (fun u=>∑ k,gradient c.place (inverseCoord c u) i k*gradient c.place (inverseCoord c u) j k) y
  exact ContDiffAt.sum fun k _=>(ent i k).mul (ent j k)
end
end Ericksen.Repeated
