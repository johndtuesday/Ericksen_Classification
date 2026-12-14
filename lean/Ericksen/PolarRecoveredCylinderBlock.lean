import Ericksen.PolarSymbolMetricRecovery
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A finite zoom has determinant one, and its matrix inverse is its
cofactor and the true pullback metric, including its symmetry. -/
theorem pole_zoom_gram_cofactor {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (δ h : ℝ) (k : ℤ) (x : V) :
    let Z : Mat:=poleZoomStrain g δ h k x
    Z⁻¹=Z.adjugate ∧ Z.adjugate.transpose=Z.adjugate := by
  intro Z
  let f:=g.frame (poleZoomLabel δ h k x)
  let F:=placed f.chart
  let p:=f.chart.base.coords
  have eq : Z=inverseStrain F p := by change inverseStrain F _=_;rw [show p=tubeLogPosition _ from g.mark _]
  obtain ⟨_,_,mem,_,vol⟩:=f.inc.1
  have det : (jac F p).det=1 := vol _ mem
  rw [eq]
  constructor
  · have one : (inverseStrain F p).det=1 := by simp [inverseStrain,det_mul,det_transpose,det_adjugate,det]
    rw [Matrix.inv_def,one,Ring.inverse_one,one_smul]
  · rw [show (inverseStrain F p).adjugate=pullMetric F p from pole_material_cofactor f]
    simp [pullMetric,transpose_mul]

/-- A zero Cartesian horizontal phase along a nonzero axial velocity
forces that velocity to be an eigenvector of the limiting material metric. -/
theorem pole_zero_phase_axis (M : Mat) (H : ℝ) (nh : H≠0) (nw : dot (H • basisVector 2) (M.mulVec (H • basisVector 2))≠0)
    (zero : poleGramPhase M (H • basisVector 2)=0) :
    M.mulVec (basisVector 2)=M 2 2 • basisVector 2 := by
  have a (i : Fin 2) := congrFun zero i
  have h (i : Fin 2) : H*M i.castSucc 2=0 := by
    let v : V:=H • basisVector 2
    have eq : M.mulVec v i.castSucc/dot v (M.mulVec v)-v i.castSucc/dot v v=0 := a i
    have hor : v i.castSucc=0 := by fin_cases i <;> simp [v,basisVector]
    rw [hor,zero_div,sub_zero] at eq
    have kill := (div_eq_zero_iff.mp eq).resolve_right nw
    simpa [v,mulVec_smul,mulVec,dotProduct,basisVector,Fin.sum_univ_three,mul_comm] using kill
  ext k;fin_cases k
  · simpa [mulVec,dotProduct,basisVector,Fin.sum_univ_three] using (mul_eq_zero.mp (h 0)).resolve_left nh
  · simpa [mulVec,dotProduct,basisVector,Fin.sum_univ_three] using (mul_eq_zero.mp (h 1)).resolve_left nh
  · simp [mulVec,dotProduct,basisVector,Fin.sum_univ_three]

/-- The spatial horizontal log-Jacobian reads the de-rotated material
block multiplied by exp(2l). This identity holds for every matrix. -/
theorem pole_log_metric_cyl_entries (M : Mat) (p : P) (a b : Fin 2) :
    poleHorizontalMetric polePhysicalPose M (sliceMap p) a b =
      Real.exp (2*p 0)*poleCylTensor (p 1) M a.castSucc b.castSucc := by
  let R:=F3.rotation (p 1)
  have ort : R*R.transpose=1 := mul_eq_one_comm.mp (F3.rotation_transpose_mul _)
  have rep : M=BlockStress.conjugate (posedPolarFrame polePhysicalPose ((sliceMap p) 1)) (poleCylTensor (p 1) M) := by
    simp only [posedPolarFrame,polePhysicalPose,one_mul]
    change M=R*(R.transpose*M*R.transpose.transpose)*R.transpose
    simp [Matrix.mul_assoc,←Matrix.mul_assoc R R.transpose,ort]
  conv_lhs => rw [rep,pole_log_metric_block]
  rfl

/-- Symmetry and the axial eigenvalue restore all nine entries from the
three scaled horizontal readings, with signed radial-angular shear. -/
theorem pole_cyl_recover_entries (M : Mat) (p : P) (κ : ℝ) (G : Sym) (sym : M.transpose=M)
    (axis : M.mulVec (basisVector 2)=κ • basisVector 2)
    (met : (![poleHorizontalMetric polePhysicalPose M (sliceMap p) 0 0,
      poleHorizontalMetric polePhysicalPose M (sliceMap p) 0 1,poleHorizontalMetric polePhysicalPose M (sliceMap p) 1 1]:Sym)
      =Real.exp (2*p 0) • G) :
    poleCylTensor (p 1) M=!![G 0,G 1,0;G 1,G 2,0;0,0,κ] := by
  let C:=poleCylTensor (p 1) M
  have sym' : C.transpose=C := by simp [C,poleCylTensor,BlockStress.conjugate,transpose_mul,sym,Matrix.mul_assoc]
  have rc (i j : Fin 2) (b : Fin 3) (h : poleHorizontalMetric polePhysicalPose M (sliceMap p) i j=Real.exp (2*p 0)*G b) :
      C i.castSucc j.castSucc=G b := by
    rw [pole_log_metric_cyl_entries] at h;exact mul_left_cancel₀ (Real.exp_pos _).ne' h
  have hh₀ := rc 0 0 0 (congrFun met 0)
  have hh₁ := rc 0 1 1 (congrFun met 1)
  have hh₂ := rc 1 1 2 (congrFun met 2)
  have axis' (t : Fin 3) : M t 2=(κ • (basisVector 2:V)) t := by simpa [mulVec,dotProduct,basisVector,Fin.sum_univ_three] using congrFun axis t
  have colz (i : Fin 3) : C i 2=(κ • (basisVector 2:V)) i := by
    fin_cases i <;> simp [C,poleCylTensor,BlockStress.conjugate,F3.rotation,mul_apply,Fin.sum_univ_three,axis',basisVector]
  have tr (i j : Fin 3) : C j i=C i j := congrFun (congrFun sym' i) j
  have z0 : C 0 2=0 := by simpa [basisVector] using colz 0
  have z1 : C 1 2=0 := by simpa [basisVector] using colz 1
  change C=_
  ext i j;fin_cases i <;> fin_cases j
  · exact hh₀
  · exact hh₁
  · exact z0
  · exact (tr 0 1).trans hh₁
  · exact hh₂
  · exact z1
  · exact (tr 0 2).trans z0
  · exact (tr 1 2).trans z1
  · simpa [basisVector] using colz 2

end
end Ericksen.Plane.Dilation
