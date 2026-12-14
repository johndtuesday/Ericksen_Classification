import Ericksen.ProperClosedSphere

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The actual material section admits local inverse flow charts for every
sufficiently late based curve. The density floor comes from the finite
material sections, whose label maps vary with the frame. -/
theorem proper_material_lifts {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y : Generator 1) (p : V)
    (cen : Y.field p=0) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u)) :
    ∀ᶠ n in atTop,∀ X : ℝ → V,X 0=0 → ContDiffAt ℝ 2 X 0 →
      ∃ h : ℝ → V,h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
        properSectionFlow (sourceOrbitSlice Q m.toMarkedCylinder n) Y p ∘ h =ᶠ[𝓝 0] X := by
  let dev:=sourceSectionDevelopment m B 0 0 nz
  have pv : 0<dot Q.u Q.u:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>Q.material_nonzero (dotProduct_self_eq_zero.mp eq.symm))
  obtain ⟨δ,pδ,den⟩:=proper_density_floor dev Y cu small pv one_ne_zero
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  filter_upwards [den] with n hn X x0 reg
  exact proper_curve_lift _ Y p cen (inv_ne_zero (norm_ne_zero_iff.mpr (nz _))) _ ((B.jets 2).1.regular n _ mark)
    (abs_pos.mp (pδ.trans_le (hn _ mark))) X (x0.trans (dev.based n).symm) reg

/-- A convergent family of Cartesian bases with a nonsingular limit
recovers the limit of the coefficients of any convergent vector reading. -/
theorem proper_moving_basis_coefficients {A : ℕ → Mat} {J : Mat} {x y : ℕ → V} {v : V}
    (basis : Tendsto A atTop (𝓝 J)) (nd : J.det≠0) (obs : Tendsto x atTop (𝓝 v))
    (eq : ∀ᶠ n in atTop,(A n).mulVec (y n)=x n) :
    Tendsto y atTop (𝓝 (J⁻¹.mulVec v)) ∧ J.mulVec (J⁻¹.mulVec v)=v := by
  have ds:=continuous_id.matrix_det.continuousAt.tendsto.comp basis
  have near:=ds.eventually (isOpen_ne.mem_nhds nd)
  have inv : ContinuousAt (fun u : ℝ=>Ring.inverse u) J.det:=by simpa only [Ring.inverse_eq_inv] using (continuousAt_inv₀ nd)
  have c:=((continuousAt_matrix_inv J inv).tendsto.comp basis).prodMk_nhds obs
  have mv : Continuous (fun p : Mat×V=>p.1.mulVec p.2):=continuous_fst.matrix_mulVec continuous_snd
  constructor
  · apply (mv.continuousAt.tendsto.comp c).congr'
    filter_upwards [near,eq] with n hn e
    change (A n)⁻¹.mulVec (x n)=y n
    change (A n).det ≠ 0 at hn
    rw [←e,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mulVec]
  · rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nd),one_mulVec]

private def transverseBasis (L : P →L[ℝ] V) (u : V) : Mat :=
  Matrix.transpose (Matrix.of ![L (basisVector 0),L (basisVector 1),u])

private theorem transverse_apply (L : P →L[ℝ] V) (u a : V) :
    (transverseBasis L u).mulVec a=L (orbitProjection a)+a 2 • u := by
  have pair : orbitProjection a=a 0 • basisVector 0+a 1 • basisVector 1:=by
    funext i;fin_cases i <;> simp [orbitProjection,basisVector]
  rw [pair,map_add,map_smul,map_smul]
  funext i;simp [transverseBasis,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

/-- The entire material three-column matrix converges and its limiting
determinant is nonzero, using the uniform density floor at the mark. The
horizontal columns are the derivatives of the limiting material section. -/
theorem proper_material_basis_limit {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y : Generator 1)
    (nz : ∀ n,brackets (g n).state≠0) (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u)) :
    let A:=fun n=>(properOrbitReading Y (sourceOrbitSlice Q m.toMarkedCylinder n) m.label).axes m.label
    ∃ J : Mat,J.det≠0 ∧ Tendsto A atTop (𝓝 J) ∧ ∀ u : V,
      J.mulVec u=fderiv ℝ m.sourceOffset m.label (orbitProjection u)+u 2 • Q.u := by
  let S:=sourceOrbitSlice Q m.toMarkedCylinder;let dev:=sourceSectionDevelopment m B 0 0 nz
  let A:=fun n=>(properOrbitReading Y (S n) m.label).axes m.label
  let L:=fderiv ℝ m.sourceOffset m.label;let J:=transverseBasis L Q.u
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  have df:=derivative_limit_of_jets isOpen_ball (B.jets 2).1 (fun x hx=>B.material.tendsto_at (ball_subset_closedBall hx)) mark
  have tan (i) := (ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp df
  have vel : Tendsto (fun n=>(properOrbitReading Y (S n) m.label).velocity m.label) atTop (𝓝 Q.u):=by
    apply cu.congr;intro n
    rw [proper_reading_velocity,show (S n).position m.label=0 from dev.based n,smul_zero,add_zero];rfl
  have lim : Tendsto A atTop (𝓝 J):=by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
    fin_cases j
    · exact tendsto_pi_nhds.mp (tan 0) i
    · exact tendsto_pi_nhds.mp (tan 1) i
    · exact tendsto_pi_nhds.mp vel i
  have pv : 0<dot Q.u Q.u:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>Q.material_nonzero (dotProduct_self_eq_zero.mp eq.symm))
  obtain ⟨δ,pδ,den⟩:=proper_density_floor dev Y cu small pv one_ne_zero
  have lb : δ≤|J.det|:=ge_of_tendsto (continuous_id.matrix_det.continuousAt.tendsto.comp lim).abs
    (den.mono fun n h=>by change δ≤|(A n).det|;rw [show (A n).det=_ from axes_det ..];exact h _ mark)
  exact ⟨J,abs_pos.mp (pδ.trans_le lb),lim,transverse_apply L Q.u⟩

/-- A material curve's measured limiting transverse velocity determines
the limit of its actual lifted three-velocity and gives a nonzero developed
planar velocity, without assuming bounds on the inverse lift derivatives. -/
theorem proper_material_lift_velocity {d box g s t} {Q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c Q.u Q.v) (B : SliceDisk Q m.toMarkedCylinder) (Y : Generator 1)
    (p : V) (cen : Y.field p=0) (nz : ∀ n,brackets (g n).state≠0)
    (small : Tendsto (fun n=>(g (Q.index n)).scale) atTop (𝓝 0))
    (cu : Tendsto (fun n=>Y.field (inverseCoord (g (Q.index n)).chart (g (Q.index n)).point)) atTop (𝓝 Q.u))
    (φ : ℕ → ℕ) (mono : StrictMono φ) (X h : ℕ → ℝ → V) (v : V)
    (based : ∀ n,h n 0=sliceMap m.label) (reg : ∀ n,ContDiffAt ℝ 2 (h n) 0)
    (agree : ∀ᶠ n in atTop,properSectionFlow (sourceOrbitSlice Q m.toMarkedCylinder (φ n)) Y p ∘ h n =ᶠ[𝓝 0] X n)
    (trans : ∀ a : ℝ,v≠a • Q.u) (vel : Tendsto (fun n=>deriv (X n) 0) atTop (𝓝 v)) :
    ∃ w : V,Tendsto (fun n=>deriv (h n) 0) atTop (𝓝 w) ∧
      ∃ b : P,b≠0 ∧ Tendsto (fun n=>deriv (planar 1 0 ∘ orbitProjection ∘ h n) 0) atTop (𝓝 b) := by
  let S n:=sourceOrbitSlice Q m.toMarkedCylinder (φ n)
  let A n:=(properOrbitReading Y (S n) m.label).axes m.label
  obtain ⟨J,nd,lim,act⟩:=proper_material_basis_limit m B Y nz small cu
  have mark : m.label∈ball m.label B.radius:=mem_ball_self B.positive
  have eq:=agree.mono fun n h₀=>show (A n).mulVec (deriv (h n) 0)=deriv (X n) 0 by
    let F:=properSectionFlow (S n) Y p
    have r:=((B.jets 1).1.regular (φ n) _ mark)
    have df : DifferentiableAt ℝ F (sliceMap m.label):=(proper_flow_regular _ _ _ _ 1 (by simpa only [labels_slice] using r)).differentiableAt le_rfl
    have mat:=proper_flow_basis (S n) Y p m.label cen (inv_ne_zero (norm_ne_zero_iff.mpr (nz _))) r
    have d:=((based n).symm ▸ df).hasFDerivAt.comp_hasDerivAt 0 ((reg n).differentiableAt (by norm_num)).hasDerivAt
    rw [←h₀.deriv_eq,show deriv (F ∘ h n) 0=_ from d.deriv,based n]
    change ((properOrbitReading Y (S n) m.label).axes m.label).mulVec _=_
    rw [←mat,chartJac_eq df,mat_action]
  obtain ⟨raw,back⟩:=proper_moving_basis_coefficients (lim.comp mono.tendsto_atTop) nd vel eq
  let w:=J⁻¹.mulVec v;let T:=planar 1 0
  let b:=fderiv ℝ T m.label (orbitProjection w)
  have hyp : DifferentiableAt ℝ T m.label:=(planar_area 1 0 m.label).1
  have ct : Continuous (fun u : V=>fderiv ℝ T m.label (orbitProjection u)):=(fderiv ℝ T m.label).continuous.comp orbitProjection.continuous
  have dv : Tendsto (fun n=>deriv (T ∘ orbitProjection ∘ h n) 0) atTop (𝓝 b):=by
    apply (ct.continuousAt.tendsto.comp raw).congr;intro n
    have at0 : orbitProjection (h n 0)=m.label:=by rw [based,labels_slice]
    have df0 : HasFDerivAt T (fderiv ℝ T m.label) (orbitProjection (h n 0)):=at0.symm ▸ hyp.hasFDerivAt
    have dh:=orbitProjection.hasFDerivAt.comp_hasDerivAt 0 ((reg n).differentiableAt (by norm_num)).hasDerivAt
    exact (df0.comp_hasDerivAt 0 dh).deriv.symm
  let E:=(sourceSectionDevelopment m B 0 0 nz).plane
  have l:=E.hasFDerivAt.comp m.label (hyp.hasFDerivAt.sub_const (T m.label))
  have iden : fderiv ℝ m.sourceOffset m.label (orbitProjection w)=E b:=by
    change fderiv ℝ (E ∘ fun z=>T z-T m.label) m.label (orbitProjection w)=E b
    rw [l.fderiv];rfl
  refine ⟨w,raw,b,?_,dv⟩
  intro z
  apply trans (w 2)
  calc
    v=J.mulVec w:=back.symm
    _=E b+w 2 • Q.u:=by rw [act,iden]
    _=w 2 • Q.u:=by rw [z,map_zero,zero_add]

end
end Ericksen.Plane.Dilation
