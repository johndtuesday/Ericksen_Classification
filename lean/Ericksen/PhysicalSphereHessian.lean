import Ericksen.SphereCurvature

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

private theorem curve_dot {f g : ℝ → V} {a b : V} (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0) :
    HasDerivAt (fun t=>dot (f t) (g t)) (dot a (g 0)+dot (f 0) b) 0 := by
  have ent (i : Fin 3):=(((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 df).mul
      ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 dg))
  simpa [dot,Finset.sum_add_distrib] using HasDerivAt.sum (u:=Finset.univ) (fun i _=>ent i)

private theorem on_circle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (p x : V)
    {r : ℝ} (B : Mat) (pt : x=p+r • B 0) (i : Fin 2) (df : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t=>f (coneCircle p r B i.succ t)) (fderiv ℝ f x (r • B i.succ)) 0 := by
  have hc : coneCircle p r B i.succ 0=x:=by simpa [coneCircle] using pt.symm
  have h:=((hc ▸ df : DifferentiableAt ℝ f (coneCircle p r B i.succ 0)).hasFDerivAt.comp_hasDerivAt 0
    (cone_circle_velocity p r B i.succ))
  simpa only [hc] using h

/-- For every angle the scalar, squared speed and the two tangent
components are the actual parallel great-circle Gram observations. -/
theorem sphere_circle_observations (T : V → Mat) (p : V) {r : ℝ} (hr : 0<r) (B : Mat) (ort : B.transpose*B=1)
    (i : Fin 2) (t : ℝ) :
    let z:=coneCircle p r B i.succ t
    let G:=circleGram T p r B i t
    coneReading T p z=G 0 0 ∧ coneSpeed T p z=Real.sqrt (gradientSquare G) ∧
      ∀ j,dot (coneGradient T p z) (circleParallel B i.succ (Fin.succ j) t)=angularCovector G j := by
  intro z G
  let E:=circleRuler B i t
  have pt : z=p+r • E 0:=rfl
  have eq : sphereGram T p r E=G:=rfl
  have h:=cone_gradient_readings T p hr E (circle_ruler_orthogonal B ort i t)
  rw [←pt,eq] at h
  exact ⟨h.1,by rw [←h.2.2,Real.sqrt_sq (show 0≤coneSpeed T p z from Real.sqrt_nonneg _)],h.2.1⟩

/-- The normalized material fields differentiate the angular gradient
length exactly as the two physical great-circle speed observations do. -/
theorem sphere_speed_rates (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) (i : Fin 2) :
    along (sphereField T p i) (coneSpeed T p) x=gradientSpeedRate (circleGram T p (coneRadius p x) (coneFrame T p x) i) := by
  let B:=coneFrame T p x
  obtain ⟨o,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have h:=on_circle (coneSpeed T p) p x B pt i ((cone_frame_regular T p x hr hv reg).2.2.1.differentiableAt (by decide))
  have eq:=funext fun t=>(sphere_circle_observations T p hr B o i t).2.1
  rw [eq] at h
  exact h.deriv.symm

/-- The Cartesian material fields see the physical radius reading increase
at speed v along the gradient, and remain constant transversally. -/
theorem sphere_reading_rates {F : V → V} (p q x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x)
    (reg : ContDiffAt ℝ 3 F x) (law : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q) :
    let T:=pullMetric F
    along (sphereField T p 0) (coneReading T p) x=coneSpeed T p x ∧ along (sphereField T p 1) (coneReading T p) x=0 := by
  intro T
  let B:=coneFrame T p x
  obtain ⟨o,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have d:=(cone_frame_regular T p x hr hv (cone_pull_metric_regular reg)).1.differentiableAt (by decide)
  have jets:=physical_radius_angular_jets p q _ hr.ne' B (pt ▸ reg.of_le (by decide)) (pt ▸ law)
  have eq (i : Fin 2) : along (sphereField T p i) (coneReading T p) x=angularCovector (sphereGram T p (coneRadius p x) B) i := by
    have h:=on_circle (coneReading T p) p x B pt i d
    rw [funext fun t=>(sphere_circle_observations T p hr B o i t).1] at h
    exact h.unique (jets.1 i)
  have g:=canonical_angular_readings T p x hr hv
  exact ⟨(eq 0).trans g.1,(eq 1).trans g.2⟩

/-- The diagonal spherical Hessian entries are Xv and vβ. The purely
radial velocity of the parallel tangent row contributes zero to each entry. -/
theorem sphere_hessian_diagonal (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    let g:=circleGram T p (coneRadius p x) (coneFrame T p x)
    let H:=fun i : Fin 2=>deriv (fun t=>angularCovector (g i t) i) 0
    H 0=along (sphereField T p 0) (coneSpeed T p) x ∧ H 1=coneSpeed T p x*sphereConnection T p 1 x := by
  intro g H
  let B:=coneFrame T p
  let X:=sphereField T p
  let w:=coneGradient T p
  let v:=coneSpeed T p
  let n:=fun z=>B z 1
  obtain ⟨ort,pt,w0⟩:=cone_frame_orthogonal T p x hr hv
  have R:=cone_frame_regular T p x hr hv reg
  have wp : w=ᶠ[𝓝 x] fun z=>v z • n z := by
    filter_upwards [((cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)),
      (R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv))] with z a b
    exact (cone_frame_orthogonal T p z a b).2.2
  have d (i : Fin 2) : H i=dot (Tilt.dir (X i) w x) (B x i.succ) := by
    have h:=curve_dot (on_circle w p x (B x) pt i (R.2.1.differentiableAt (by decide))) (circle_parallel_velocity (B x) i.succ i.succ)
    rw [funext fun t=>(sphere_circle_observations T p hr (B x) ort i t).2.2 i] at h
    have he : dotProduct (B x 1) (B x 0)=0:=by simpa using sphere_row_dot ort 1 0
    have c0 : coneCircle p (coneRadius p x) (B x) i.succ 0=x:=by simpa [coneCircle] using pt.symm
    have z : dot (w x) (-(B x 0))=0:=by
      change dotProduct (coneGradient T p x) (-(B x 0))=0;rw [w0,smul_dotProduct,dotProduct_neg,he];simp
    simpa only [ite_true,if_pos rfl,circleParallel,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,sub_zero,c0,z,add_zero] using h.deriv
  have dw (i : Fin 2) : Tilt.dir (X i) w x=v x • Tilt.dir (X i) n x+along (X i) v x • n x :=
    (DFunLike.congr_fun wp.fderiv_eq _).trans (Tilt.dir_smul _ _ _ (R.2.2.1.differentiableAt (by decide)) ((R.2.2.2 1).differentiableAt (by decide)))
  have ij (i j : Fin 3) : dotProduct (B x i) (B x j)=if i=j then 1 else 0:=sphere_row_dot ort i j
  constructor
  · rw [d,dw];change dotProduct (_+_) (B x 1)=_
    rw [(sphere_connection_rows T p x hr hv reg 0).1]
    simp [←show B=coneFrame T p from rfl,n,add_dotProduct,smul_dotProduct,neg_dotProduct,ij];rfl
  · rw [d,dw];change dotProduct (_+_) (B x 2)=_
    change dotProduct (v x • Tilt.dir (X 1) n x+along (X 1) v x • B x 1) (B x 2)=_
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,ij];simp;simp [sphereConnection,v,X,n,B,dot,dotProduct]

end
end Ericksen.Plane.Dilation
