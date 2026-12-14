import Ericksen.MaterialAdjugatePressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- The radius ratio sampled on an actual material great circle through the mark. -/
def radiusRatio (F : V → V) (p q : V) (r : ℝ) (E : Mat) (i : Fin 2) (t : ℝ) :=
  let Y:=F (coneCircle p r E i.succ t)-q
  dot Y Y/r^2

/-- A Cartesian tensor reading of the pullback is the dot product of the two
actual derivative columns, for arbitrary Cartesian directions. -/
theorem read_pull_metric {F : V → V} {x : V} (df : DifferentiableAt ℝ F x) (u v : V) :
    readTensor (pullMetric F x) u v=dot (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have eq (T : Mat) : readTensor T u v=dotProduct u (T.mulVec v) := by
    simp only [readTensor,dotProduct,mulVec,Finset.mul_sum];congr 1;ext i;congr 1;ext j;ring
  rw [eq,pullMetric,chartJac_eq df,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose,
    mat_action,mat_action];rfl

/-- Centered Euler matching gives degree zero for every Cartesian strain entry
along the physical radius; the source and target centers may both be nonzero. -/
theorem centered_gram_radial {F : V → V} {p q x : V} (reg : ContDiffAt ℝ 2 F x)
    (law : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) :
    tensorDirection (pullMetric F) x (x-p)=0 := by
  let K:=fun z : V=>z-p
  let H:=fun z : V=>z-q
  have kd (v : V) : HasFDerivAt K (ContinuousLinearMap.id ℝ V) v := (hasFDerivAt_id v).sub_const _
  have hd (v : V) : HasFDerivAt H (ContinuousLinearMap.id ℝ V) v := (hasFDerivAt_id v).sub_const _
  ext i j
  have h:=Tilt.development_lie_reading F K H reg (kd x).differentiableAt (hd (F x)).differentiableAt
    (law.mono fun z e=>e.symm) (basisVector i) (basisVector j)
  have eq : (fun z=>pullMetric F z i j)=ᶠ[𝓝 x] fun z=>Tilt.derivativeMetric F z (basisVector i) (basisVector j) := by
    filter_upwards [reg.eventually (by norm_num)] with z rz
    rw [pullMetric,chartJac_eq (rz.differentiableAt (by norm_num))];rfl
  rw [(hd _).fderiv,(kd _).fderiv] at h
  simp only [ContinuousLinearMap.id_apply] at h
  change fderiv ℝ (fun z=>pullMetric F z i j) x (x-p)=0
  rw [eq.fderiv_eq]
  unfold along at h
  unfold Tilt.derivativeMetric at h ⊢
  dsimp only [K] at h
  linarith

/-- The radial Gram entry and mixed entries equal the squared physical radius
ratio and half of its actual great-circle derivative at a regular ray. -/
theorem radius_ratio_first_jet {F : V → V} (p q : V) (r : ℝ) (nr : r≠0) (E : Mat) (a : Fin 2)
    (reg : DifferentiableAt ℝ F (p+r • E 0)) (law : fderiv ℝ F (p+r • E 0) (r • E 0)=F (p+r • E 0)-q) :
    let G:=BlockStress.conjugate E (pullMetric F (p+r • E 0))
    radiusRatio F p q r E a 0=G 0 0 ∧
    HasDerivAt (radiusRatio F p q r E a) (angularCovector G a) 0 := by
  intro G
  let X:=coneCircle p r E a.succ
  have x0 : X 0=p+r • E 0 := by simp [X,coneCircle]
  have dF : DifferentiableAt ℝ F (X 0) := x0 ▸ reg
  have vel:=((dF.hasFDerivAt.comp_hasDerivAt 0 (cone_circle_velocity p r E a.succ)).sub_const q)
  let Y:=fun t=>F (X t)-q
  have veloc : HasDerivAt Y (r • fderiv ℝ F (p+r • E 0) (E a.succ)) 0 := by simpa [Y,X,x0,map_smul,coneCircle] using vel
  have y0 : Y 0=r • fderiv ℝ F (p+r • E 0) (E 0) := by simpa [Y,x0,map_smul] using law.symm
  have en (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 veloc
  have norm := (HasDerivAt.sum (u:=Finset.univ) fun i _=>(en i).mul (en i)).div_const (r^2)
  have eq (i j) : G i j=dot (fderiv ℝ F (p+r • E 0) (E i)) (fderiv ℝ F (p+r • E 0) (E j)) :=
    (conjugate_reading _ E i j).trans (read_pull_metric reg _ _)
  constructor
  · change dotProduct (Y 0) (Y 0)/r^2=_
    rw [y0,smul_dotProduct,dotProduct_smul,eq];change r*(r*_)/r^2=_;unfold dotProduct dot;field_simp [nr];ring
  · convert norm using 1
    simp only [Function.comp_apply,ContinuousLinearMap.proj_apply,Pi.smul_apply,smul_eq_mul,y0,angularCovector,eq,dot]
    field_simp [nr];simp only [Fin.sum_univ_three];ring

/-- Two scalar pressure differentials in the original spherical chart and their
physical identification with the radius ratio. The block divergences use the two
parallel great-circle derivatives of the shape metric, including its inverse. -/
def angularPressureLaws (F : V → V) (p q : V) (P Q : V → ℝ) (r : ℝ) (E : Mat) : Prop :=
  let T:=pullMetric F
  let G:=BlockStress.conjugate E (T (p+r • E 0))
  ∀ a : Fin 2,radiusRatio F p q r E a 0=G 0 0 ∧
    HasDerivAt (radiusRatio F p q r E a) (angularCovector G a) 0 ∧
    HasDerivAt (P ∘ coneCircle p r E a.succ) (blockDivergence forwardBlock T p r E a+3/2*angularCovector G a) 0 ∧
    HasDerivAt (Q ∘ coneCircle p r E a.succ) (blockDivergence inverseBlock T p r E a-
      3/(2*(G 0 0)^2)*((angularShape G)⁻¹.mulVec (angularCovector G) a)) 0

private theorem pressure_on_circle {T : V → Mat} {P : V → ℝ} (p : V) (r : ℝ) (E : Mat) (i : Fin 3)
    (dp : DifferentiableAt ℝ P (p+r • E 0))
    (bal : ∀ j,divergence T (p+r • E 0) j=fderiv ℝ P (p+r • E 0) (basisVector j)) :
    HasDerivAt (P ∘ coneCircle p r E i) (r*dot (E i) (divergence T (p+r • E 0))) 0 := by
  have d : DifferentiableAt ℝ P (coneCircle p r E i 0) := by simpa [coneCircle] using dp
  have h:=d.hasFDerivAt.comp_hasDerivAt 0 (cone_circle_velocity p r E i)
  convert h using 1
  simp only [coneCircle,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,map_smul,smul_eq_mul]
  rw [differential_basis_sum];simp [dot,bal,mul_comm]

/-- The radial entry of a unit-volume physical Gram is nonzero in every orthogonal ruler. -/
theorem radial_gram_ne_zero {F : V → V} {x : V} {E : Mat} (df : DifferentiableAt ℝ F x)
    (vol : (chartJac F x).det=1) (ort : E.transpose*E=1) :
    BlockStress.conjugate E (pullMetric F x) 0 0≠0 := by
  rw [conjugate_reading,read_pull_metric df];intro h
  have z : fderiv ℝ F x (E 0)=0 := dotProduct_self_eq_zero.mp h
  rw [←mat_action] at z
  have inj := congrArg (fun v : V=>(jac F x).adjugate.mulVec v) z
  dsimp only at inj
  rw [mulVec_mulVec,adjugate_mul,←chartJac_eq df,vol,one_smul,one_mulVec,mulVec_zero] at inj
  have eq:=congrArg (fun M : Mat=>M (0:Fin 3) 0) (mul_eq_one_comm.mp ort)
  simp [Matrix.mul_apply,inj] at eq

/-- For a matched nonzero-rate pair of pure dilations on an actual incompressible
based frame, both angular pressure laws hold throughout a real material
neighborhood, in every orthonormal frame at every positive radius about the
actual center. Neither the dimension bound nor a twisting assumption is needed. -/
theorem matched_dilations_angular_pressures {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D K : Generator k) (sd : D.spin=0) (sk : K.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=K.field (placed f.chart x)) :
    ∃ p q P Q,D.field p=0 ∧ K.field q=0 ∧
      pressureBalances (pullMetric (placed f.chart)) P f.chart.base.coords ∧
      pressureBalances (fun z=>(pullMetric (placed f.chart) z).adjugate) Q f.chart.base.coords ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 →
        x=p+r • E 0 → angularPressureLaws (placed f.chart) p q P Q r E := by
  obtain ⟨p,q,dp,dq,eul⟩:=pure_dilation_euler_germ f nk D K sd sk push
  obtain ⟨P,Q,fp,ip⟩:=paired_material_gram_pressures f.chart f.inc
  obtain ⟨N,op,mem,sub,vol⟩:=f.inc.1
  let F:=placed f.chart
  let T:=pullMetric F
  have loc : ∀ᶠ x in 𝓝 f.chart.base.coords,ContDiffAt ℝ 2 F x ∧
      (chartJac F x).det=1 ∧ (T x).transpose=T x ∧ (T x).det=1 := by
    filter_upwards [op.mem_nhds mem] with x hx
    have reg : ContDiffAt ℝ 2 F x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds (sub hx))).of_le (by decide)
    have v : (chartJac F x).det=1 := by rw [chartJac_eq (reg.differentiableAt (by norm_num))];exact vol x hx
    refine ⟨reg,v,?_,?_⟩
    · ext i j; exact pullMetric_symmetric .. 
    · simp [T,pullMetric,det_mul,v]
  refine ⟨p,q,P,Q,dp,dq,fp,ip,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr eul,eventually_eventually_nhds.mpr loc,fp,ip] with x law germ hp hq
  rintro r hr E ort rfl
  have d:=germ.self_of_nhds
  have reg:=d.1.differentiableAt (by norm_num)
  have h0:=centered_gram_radial d.1 law
  have radial : tensorDirection T (p+r • E 0) (E 0)=0 := by
    ext i j
    have ent:=congrArg (fun m : Mat=>m i j) h0
    change fderiv ℝ (fun z=>T z i j) _ _=0 at ent ⊢
    simpa [map_smul,hr.ne'] using ent
  intro a
  have data:=radius_ratio_first_jet p q r hr.ne' E a reg (by simpa using law.self_of_nhds)
  have two:=paired_angular_forces T p r E a ort (pullMetric_diff F d.1) radial
    (germ.mono fun z h=>h.2.2) (radial_gram_ne_zero reg d.2.1 ort)
  exact ⟨data.1,data.2,two.1 ▸ pressure_on_circle p r E a.succ hp.1 hp.2,
    two.2 ▸ pressure_on_circle p r E a.succ hq.1 hq.2⟩

end
end Ericksen.Plane.Dilation
