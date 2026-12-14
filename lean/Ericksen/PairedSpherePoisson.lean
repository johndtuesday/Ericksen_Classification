import Ericksen.SphericalRadialWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private theorem mixed_curve_rate (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0)) :
    deriv (fun t=>circleGram T p r E a t 0 a.succ) 0=
    r*readTensor (tensorDirection T (p+r • E 0) (E a.succ)) (E 0) (E a.succ)+
    readTensor (T (p+r • E 0)) (E a.succ) (E a.succ)-readTensor (T (p+r • E 0)) (E 0) (E 0) := by
  let N:=fun t : ℝ=>Real.cos t • E 0+Real.sin t • E a.succ
  have ns : HasDerivAt N (E a.succ) 0 := by simpa [N] using
    (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E a.succ)))
  have h:=curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
    (cone_circle_velocity p r E a.succ) ns (circle_parallel_velocity E a.succ a.succ)
  simp only [circleGram,conjugate_reading]
  have h' := h.deriv
  change deriv (fun t=>readTensor (T (coneCircle p r E a.succ t)) (N t) (circleParallel E a.succ a.succ t)) 0=_ at h' ⊢
  rw [h'];simp [N,coneCircle,circleParallel,readTensor,tensorDirection,Finset.mul_sum,sub_eq_add_neg]
  congr 2;congr 1;ext i;congr 1;ext j;ring

/-- The radial divergence and trace give the full unaveraged spherical Poisson
equation of the physical radius ratio at each off-center point. -/
theorem sphere_poisson_identity {F : V → V} (p q : V) (r : ℝ) (nr : r≠0) (E : Mat)
    (ort : E.transpose*E=1) (reg : ContDiffAt ℝ 2 F (p+r • E 0))
    (euler : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q) :
    sphereRadiusLaplacian F p q r E+6*radiusRatio F p q r E 0 0=
      2*(dot (divergence (pullMetric F) (p+r • E 0)) (r • E 0)+(pullMetric F (p+r • E 0)).trace) := by
  let T:=pullMetric F
  let x:=p+r • E 0
  have zero (a : Fin 2) : coneCircle p r E a.succ 0=x := by simp [coneCircle,x]
  have sym (j : Fin 2) (t : ℝ) : (circleGram T p r E j t).transpose=circleGram T p r E j t := by
    have sy (z : V) : (T z).transpose=T z := by ext;exact pullMetric_symmetric .. 
    simp [circleGram,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc,sy]
  have second (a : Fin 2) : deriv (deriv (radiusRatio F p q r E a)) 0=
      2*(r*readTensor (tensorDirection T x (E a.succ)) (E 0) (E a.succ)+
      readTensor (T x) (E a.succ) (E a.succ)-readTensor (T x) (E 0) (E 0)) := by
    have near := (cone_circle_velocity p r E a.succ).continuousAt.tendsto
    rw [zero] at near
    have e : deriv (radiusRatio F p q r E a) =ᶠ[𝓝 0] fun t=>2*circleGram T p r E a t 0 a.succ := by
      filter_upwards [near.eventually euler,near.eventually (reg.eventually (by norm_num))] with t eq sm
      rw [(circle_radius_rate p q r nr E a t (sm.differentiableAt (by norm_num)) eq).deriv]
      exact congrArg (fun z : ℝ=>2*z) (congrArg (fun G : Mat=>G 0 a.succ) (sym a t))
    have h:=curve_tensor_derivative (T:=T) (by simpa [coneCircle] using pullMetric_diff F reg)
      (cone_circle_velocity p r E a.succ)
      (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E a.succ)))
      (circle_parallel_velocity E a.succ a.succ)
    have dh : DifferentiableAt ℝ (fun t=>circleGram T p r E a t 0 a.succ) 0:=by
      simp only [circleGram,conjugate_reading];exact h.differentiableAt
    rw [e.deriv_eq,deriv_const_mul _ dh,mixed_curve_rate T p r E a (pullMetric_diff F reg)]
  have radial:=centered_gram_radial reg euler
  have rad : tensorDirection T x (E 0)=0 := by
    ext i j
    have ent:=congrArg (fun m : Mat=>m i j) radial
    change fderiv ℝ (fun z=>T z i j) _ _=0 at ent ⊢
    simpa [x,map_smul,nr] using ent
  have cor:=frame_divergence T x (E 0) E ort
  rw [Fin.sum_univ_three,rad,show readTensor 0 (E 0) (E 0)=0 by simp [readTensor]] at cor
  have tr : (BlockStress.conjugate E (T x)).trace=(T x).trace:=OrbitPair.trace_orthogonal E (T x) ort
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply,conjugate_reading] at tr
  have val:=(radius_ratio_first_jet p q r nr E 0 (reg.differentiableAt (by norm_num)) (by simpa using euler.self_of_nhds)).1
  rw [conjugate_reading] at val
  change sphereRadiusLaplacian F p q r E+6*radiusRatio F p q r E 0 0=
    2*(dotProduct (divergence T x) (r • E 0)+(T x).trace)
  rw [dotProduct_smul,dotProduct_comm (divergence T x) (E 0)]
  change _=2*(r*dot (E 0) (divergence T x)+(T x).trace)
  rw [←cor]
  simp only [sphereRadiusLaplacian,Fin.sum_univ_two,second,val,Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply]
  dsimp only [T,x] at tr ⊢
  simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at *
  linarith

/-- Source Euler matching transports back to a centered Euler law for the
actual inverse map, with the two centers exchanged. -/
theorem inverse_centered_euler (c : Chart) (p q : V)
    (law : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (x-p)=placed c x-q) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),fderiv ℝ (inverseCoord c) y (y-q)=inverseCoord c y-p := by
  let g:=inverseCoord c
  have mem:=c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have tend := (c.smoothInverse.contDiffAt mem).continuousAt.tendsto
  have left : g (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  change Tendsto g _ (𝓝 (g (placed c c.base.coords))) at tend
  rw [left] at tend
  filter_upwards [mem,tend.eventually law] with y hy h
  have back : placed c (g y)=y:=congrArg Current.coords (c.rightInv _ hy)
  rw [back] at h
  rw [←h,←mat_action,←mat_action,mulVec_mulVec,mul_eq_one_comm.mp (chart_forward_inverse_matrix c hy),one_mulVec]

/-- For any material chart with fixed Gram trace and a Gram pressure, a pure
dilation has one spherical Poisson constant on all nearby regular rays. -/
theorem chart_sphere_poisson (c : Chart) (p q : V) {L : ℝ} {P : V → ℝ}
    (eq : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (z-p)=placed c z-q)
    (bal : pressureBalances (pullMetric (placed c)) P c.base.coords)
    (trace : ∀ᶠ z in 𝓝 c.base.coords,(pullMetric (placed c) z).trace=L) :
    ∃ K : ℝ,∀ᶠ x in 𝓝 c.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
      sphereRadiusLaplacian (placed c) p q r E+6*radiusRatio (placed c) p q r E 0 0=K := by
  obtain ⟨k,work⟩:=centered_radial_work c p q eq bal
  refine ⟨2*(k+L),?_⟩
  filter_upwards [c.openSource.mem_nhds c.hasBase,work,trace,eventually_eventually_nhds.mpr eq] with x hx wk tr germ
  rintro r hr E ort rfl
  rw [sphere_poisson_identity (F:=placed c) p q r hr.ne' E ort ((c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)) germ,tr]
  simpa using congrArg (fun v : ℝ=>2*(v+L)) wk

/-- Both spherical Poisson equations in the two original Euclidean rulers.
The constants are uniform over all nearby points and angular frames. The equations
hold off their respective centers without any axial symmetry or rank assumption. -/
theorem matched_dilations_paired_poisson {d : V} (f : BasedFrame d) {k : ℝ} (nk : k≠0)
    (D K : Generator k) (sd : D.spin=0) (sk : K.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=K.field (placed f.chart x)) :
    ∃ p q S U,D.field p=0 ∧ K.field q=0 ∧
      (∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 →
        sphereRadiusLaplacian (placed f.chart) p q r E+6*radiusRatio (placed f.chart) p q r E 0 0=S) ∧
      (∀ᶠ y in 𝓝 f.point,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → y=q+r • E 0 →
        sphereRadiusLaplacian (inverseCoord f.chart) q p r E+6*radiusRatio (inverseCoord f.chart) q p r E 0 0=U) := by
  obtain ⟨p,q,zp,zq,law⟩:=pure_dilation_euler_germ f nk D K sd sk push
  obtain ⟨P,Q,bp,bq⟩:=metric_pressures_of_incompressible f.chart f.inc
  have sp := f.chart.openSource.mem_nhds f.chart.hasBase
  have tr : ∀ᶠ x in 𝓝 f.chart.base.coords,(pullMetric (placed f.chart) x).trace=(diagonal d).trace := by
    filter_upwards [sp,(f.chart.smooth.contDiffAt sp).continuousAt.tendsto.eventually f.frame] with x hx h
    have e := congrArg Matrix.trace h.2.2.1
    change (let J:=gradient f.chart.place (f.chart.inverse (f.chart.place ⟨x⟩)).coords; J*J.transpose).trace=_ at e
    rw [f.chart.leftInv x hx] at e
    rw [pullMetric,chartJac_eq (F:=placed f.chart) ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hx)).differentiableAt (by simp)),trace_mul_comm]
    exact e.trans (OrbitPair.trace_orthogonal _ _ h.2.1)
  have tri : ∀ᶠ y in 𝓝 f.point,(pullMetric (inverseCoord f.chart) y).trace=(diagonal d).adjugate.trace := by
    filter_upwards [f.frame,inverse_gram_strain_germ f.chart f.inc.1] with y h gram
    rw [gram,h.2.2.1,BlockStress.adjugate_conj _ _ h.2.1]
    exact OrbitPair.trace_orthogonal _ _ h.2.1
  obtain ⟨S,s⟩:=chart_sphere_poisson f.chart p q law bp tr
  obtain ⟨U,u⟩:=chart_sphere_poisson (reciprocalChart f.chart) q p (inverse_centered_euler f.chart p q law) bq tri
  exact ⟨p,q,S,U,zp,zq,s,u⟩

end
end Ericksen.Plane.Dilation
