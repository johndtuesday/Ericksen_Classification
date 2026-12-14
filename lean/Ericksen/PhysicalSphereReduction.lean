import Ericksen.SphericalPressureReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private def normField (F : V → V) (q : V) (r : ℝ) (x : V) := dot (F x-q) (F x-q)/r^2

private theorem norm_field_smooth {F : V → V} {x : V} (q : V) (r : ℝ) (df : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 2 (normField F q r) x := by
  apply ContDiffAt.div_const
  exact ContDiffAt.sum fun j _=>((contDiffAt_pi.mp df j).sub contDiffAt_const).mul
    ((contDiffAt_pi.mp df j).sub contDiffAt_const)

private theorem circle_gram_smooth (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t=>circleGram T p r E a t i j) 0 := by
  have rows (i : Fin 3) : DifferentiableAt ℝ (fun t=>circleRuler E a t i) 0 := by
    refine Fin.cases ?_ (fun b=>?_) i
    · exact (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E a.succ))).differentiableAt
    · exact (circle_parallel_velocity E a.succ b.succ).differentiableAt
  simp only [circleGram,conjugate_reading]
  exact (curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
    (cone_circle_velocity p r E a.succ) (rows i).hasDerivAt (rows j).hasDerivAt).differentiableAt

private theorem norm_gradient {F : V → V} (q : V) {x : V} (r : ℝ) (nr : r≠0) (U : Mat)
    (df : DifferentiableAt ℝ F x) (euler : fderiv ℝ F x (r • U 0)=F x-q) (a : Fin 2) :
    fderiv ℝ (normField F q r) x (r • U a.succ)=angularCovector (BlockStress.conjugate U (pullMetric F x)) a := by
  let Y:=fun z=>F z-q
  have dY:=df.hasFDerivAt.sub_const q
  have h:=Tilt.dot_derivative (fun _=>r • U a.succ) Y Y dY.differentiableAt dY.differentiableAt
  change fderiv ℝ (fun y=>dot (Y y) (Y y)) x (r • U a.succ)=_ at h
  have dn : DifferentiableAt ℝ (fun y=>dot (Y y) (Y y)) x := DifferentiableAt.sum fun j _=>
    (differentiableAt_pi.mp dY.differentiableAt j).mul (differentiableAt_pi.mp dY.differentiableAt j)
  change fderiv ℝ (fun y=>dot (Y y) (Y y)/r^2) x _=_
  simp only [div_eq_mul_inv]
  rw [(dn.hasFDerivAt.mul_const ((r^2)⁻¹)).fderiv]
  change (r^2)⁻¹ * (fderiv ℝ (fun y=>dot (Y y) (Y y)) x (r • U a.succ))=_
  rw [h]
  simp only [Tilt.dir,dY.fderiv,map_smul]
  rw [show Y x=r • fderiv ℝ F x (U 0) from by simpa [Y,map_smul] using euler.symm]
  rw [angularCovector,conjugate_reading,read_pull_metric df]
  change _⁻¹*((r • _) ⬝ᵥ (r • _)+(r • _) ⬝ᵥ (r • _))=2*dotProduct _ _
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [show fderiv ℝ Y x=fderiv ℝ F x from dY.fderiv]
  rw [dotProduct_comm (fderiv ℝ F x (U 0)) (fderiv ℝ F x (U a.succ))];field_simp [nr];ring

/-- In the actual transported Gram, angular mixed derivatives of N are symmetric
because they are true second derivatives of the common Cartesian radius field.
Their trace is the unaveraged spherical Laplacian. -/
theorem physical_radius_angular_jets {F : V → V} (p q : V) (r : ℝ) (nr : r≠0) (E : Mat)
    (df : ContDiffAt ℝ 2 F (p+r • E 0)) (law : ∀ᶠ y in 𝓝 (p+r • E 0),fderiv ℝ F y (y-p)=F y-q) :
    let g:=circleGram (pullMetric F) p r E
    let G:=BlockStress.conjugate E (pullMetric F (p+r • E 0))
    (∀ a,HasDerivAt (fun t=>g a t 0 0) (angularCovector G a) 0) ∧
    (∀ a b,deriv (fun t=>angularCovector (g a t) b) 0=deriv (fun t=>angularCovector (g b t) a) 0) ∧
    (∑ j : Fin 2,deriv (fun t=>angularCovector (g j t) j) 0)=sphereRadiusLaplacian F p q r E := by
  intro g G
  let x:=p+r • E 0
  let U:=normField F q r
  have at0 (a : Fin 2) : coneCircle p r E a.succ 0=x := by simp [coneCircle,x]
  have near (a : Fin 2) : Tendsto (coneCircle p r E a.succ) (𝓝 0) (𝓝 x) := at0 a ▸ (cone_circle_velocity p r E a.succ).continuousAt.tendsto
  have jet (a b : Fin 2) : (fun t=>angularCovector (g a t) b) =ᶠ[𝓝 0]
      fun t=>fderiv ℝ U (coneCircle p r E a.succ t) (r • circleParallel E a.succ b.succ t) := by
    filter_upwards [(near a).eventually law,(near a).eventually (df.eventually (by norm_num))] with t eq rt
    apply (norm_gradient q r nr (circleRuler E a t) (rt.differentiableAt (by norm_num)) _ b).symm
    simpa [coneCircle,circleRuler] using eq
  have radial (a : Fin 2) : (fun t=>g a t 0 0) =ᶠ[𝓝 0] radiusRatio F p q r E a := by
    filter_upwards [(near a).eventually law,(near a).eventually (df.eventually (by norm_num))] with t eq sm
    let B:=circleRuler E a t;let z:=coneCircle p r E a.succ t
    have zz : z-p=r • B 0 := by simp [z,B,coneCircle,circleRuler]
    change fderiv ℝ F z (z-p)=F z-q at eq
    rw [zz,map_smul] at eq
    change BlockStress.conjugate B (pullMetric F z) 0 0=dotProduct (F z-q) (F z-q)/r^2
    rw [←eq,conjugate_reading,read_pull_metric (sm.differentiableAt (by norm_num)),smul_dotProduct,dotProduct_smul]
    change dotProduct _ _=r*(r*dotProduct _ _)/r^2;field_simp [nr];ring
  have sm:=norm_field_smooth q r df
  have dU : DifferentiableAt ℝ (fderiv ℝ U) x := (sm.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have cross (a b : Fin 2) (ab : a≠b) : deriv (fun t=>angularCovector (g a t) b) 0=
      fderiv ℝ (fderiv ℝ U) x (r • E a.succ) (r • E b.succ) := by
    have ev:=(dU.hasFDerivAt.clm_apply (hasFDerivAt_const (r • E b.succ) x))
    have eq : (fun t=>angularCovector (g a t) b) =ᶠ[𝓝 0]
        (fun z=>fderiv ℝ U z (r • E b.succ)) ∘ coneCircle p r E a.succ :=
      (jet a b).mono (fun t h=>by simpa [circleParallel,ab] using h)
    have hv:= (at0 a ▸ ev).comp_hasDerivAt 0 (cone_circle_velocity p r E a.succ)
    rw [eq.deriv_eq,hv.deriv];simp [at0]
  refine ⟨fun a=>(radius_ratio_first_jet p q r nr E a (df.differentiableAt (by norm_num)) (by simpa using law.self_of_nhds)).2.congr_of_eventuallyEq (radial a),?_,?_⟩
  · intro a b;by_cases ab : a=b
    · rw [ab]
    · rw [cross a b ab,cross b a (Ne.symm ab)]
      exact sm.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  · apply Finset.sum_congr rfl;intro j _
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(near j).eventually law,(near j).eventually (df.eventually (by norm_num))] with t eq rt
    exact (circle_radius_rate p q r nr E j t (rt.differentiableAt (by norm_num)) eq).deriv.symm

/-- The reduced first-order forward and inverse pressure identities on an actual
pure-dilation chart. All differentiations are of the radius, metric and pressure
of that chart in its own parallel great-circle frames. -/
def reducedPressureLaws (F : V → V) (p : V) (P Q : V → ℝ) (S L r : ℝ) (E : Mat) : Prop :=
  let g:=circleGram (pullMetric F) p r E
  let G:=BlockStress.conjugate E (pullMetric F (p+r • E 0))
  let u:=G 0 0
  let w:=angularCovector G
  let H:=angularShape G
  ∀ a : Fin 2,
    let X:=blockDivergence weightedShape (pullMetric F) p r E a
    HasDerivAt (P ∘ coneCircle p r E a.succ)
      (X+(S/(4*u)-gradientSquare G/(4*u^2))*w a+deriv (fun t=>gradientSquare (g a t)) 0/(8*u)) 0 ∧
    HasDerivAt (Q ∘ coneCircle p r E a.succ)
      (-u*X+(u/2)*H.mulVec w a+3*gradientSquare G/(8*u)*w a+deriv (fun t=>inverseGauge L (g a t)) 0) 0

/-- At each regular radius the raw pressure balances and spherical Poisson law
of this placement imply the reduced pair, with the precise inverse gradient
gauge. Its remaining hypotheses are the original Gram determinant and trace germs. -/
theorem physical_sphere_pressure_reduction {F : V → V} (p q : V) (P Q : V → ℝ) (S L r : ℝ)
    (hr : 0<r) (E : Mat) (ort : E.transpose*E=1)
    (reg : ContDiffAt ℝ 2 F (p+r • E 0)) (law : ∀ᶠ z in 𝓝 (p+r • E 0),fderiv ℝ F z (z-p)=F z-q)
    (vol : ∀ᶠ z in 𝓝 (p+r • E 0),(chartJac F z).det=1 ∧ (pullMetric F z).trace=L)
    (bal : angularPressureLaws F p q P Q r E)
    (lap : sphereRadiusLaplacian F p q r E+6*radiusRatio F p q r E 0 0=S) :
    reducedPressureLaws F p P Q S L r E := by
  let g:=circleGram (pullMetric F) p r E
  let x:=p+r • E 0
  have at0 (j : Fin 2) : coneCircle p r E j.succ 0=x := by simp [coneCircle,x]
  have laws (j : Fin 2) : ∀ᶠ t in 𝓝 0,(g j t).transpose=g j t ∧ (g j t).det=1 ∧ (g j t).trace=L := by
    have tend:=(cone_circle_velocity p r E j.succ).continuousAt.tendsto;rw [at0] at tend
    filter_upwards [tend.eventually vol] with t z
    have ort' :=circle_ruler_orthogonal E ort j t
    have mt:=orthogonal_gram_data (T:=pullMetric F (coneCircle p r E j.succ t)) (by ext;exact pullMetric_symmetric ..)
      (by simp [pullMetric,det_mul,z.1]) ort'
    exact ⟨mt.1,mt.2,(OrbitPair.trace_orthogonal _ _ ort').trans z.2⟩
  have jet:=physical_radius_angular_jets p q r hr.ne' E reg law
  intro a
  have eq:=normal_frame_pressure_reduction g _ S L
    (fun j=>by simp [g,circleGram,circle_ruler_zero,at0,x])
    (fun j=>circle_gram_smooth _ p r E j (pullMetric_diff F reg)) laws
    (radial_gram_ne_zero (reg.differentiableAt (by norm_num)) vol.self_of_nhds.1 ort)
    jet.1 jet.2.1 (by rw [jet.2.2,←(bal 0).1];linarith) a
  exact ⟨eq.1 ▸ (bal a).2.2.1,eq.2 ▸ (bal a).2.2.2⟩

end
end Ericksen.Plane.Dilation
