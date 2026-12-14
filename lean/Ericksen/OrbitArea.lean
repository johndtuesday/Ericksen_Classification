import Ericksen.OrbitPushforward

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility
open scoped ContDiff

/-- General linear change of the oriented Euclidean triple product. -/
theorem triple_volume (M : Mat) (u v w : V) :
    dot (M.mulVec u) (crossProduct (M.mulVec v) (M.mulVec w))=M.det*dot u (crossProduct v w) := by
  change dotProduct _ _ = M.det*dotProduct _ _
  rw [triple_product_eq_det,triple_product_eq_det]
  let T : Mat := ![u,v,w]
  have mat : (![M.mulVec u,M.mulVec v,M.mulVec w] : Mat)=T*M.transpose := by
    ext i j; fin_cases i <;> simp [T,mulVec,dotProduct,mul_apply,mul_comm]
  rw [mat,det_mul,det_transpose,mul_comm]

/-- A nonzero translation annihilated by the rotation determines its spin line. -/
theorem parallel_spin (g : Generator 0) {v : V} (nv : v≠0) (rot : g.rotation v=0) :
    ∃ speed : ℝ,g.spin=speed • v := by
  classical
  have z : crossProduct v g.spin=0 := by
    have t := cross_anticomm' v g.spin
    rw [← g.rotation_eq_cross,rot,add_zero] at t; exact t
  by_contra! h
  have lin : LinearIndependent ℝ ![v,g.spin] := (LinearIndependent.pair_iff' nv).2 (fun a eq => h a eq.symm)
  exact crossProduct_ne_zero_iff_linearIndependent.mpr lin z

/-- An area coordinate for the axial translation and one commuting source
generator. Its gradient is the cross product of their velocities. -/
def orbitArea (g : Generator 0) (x : V) : ℝ :=
  g.spin 2/2*((x 0)^2+(x 1)^2)+g.translation 1*x 0-g.translation 0*x 1

theorem orbit_area_derivative (g : Generator 0) (aligned : g.spin=g.spin 2 • basisVector 2) (x w : V) :
    fderiv ℝ (orbitArea g) x w=dot (g.field x) (crossProduct (basisVector 2) w) := by
  let p (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) i : V →L[ℝ] ℝ)
  have dp (i : Fin 3) : HasFDerivAt (p i) (p i) x := (p i).hasFDerivAt
  have calcD := (((((dp 0).mul (dp 0)).add ((dp 1).mul (dp 1))).const_mul (g.spin 2/2)).add
    ((dp 0).const_mul (g.translation 1))).sub ((dp 1).const_mul (g.translation 0))
  unfold orbitArea; simp only [pow_two]
  change fderiv ℝ (fun q => g.spin 2/2*(p 0 q*p 0 q+p 1 q*p 1 q)+g.translation 1*p 0 q-g.translation 0*p 1 q) x w=_
  rw [calcD.fderiv]
  simp only [Generator.field,zero_smul,zero_add,g.rotation_eq_cross]
  rw [show crossProduct g.spin x=crossProduct (g.spin 2 • basisVector 2) x from congrArg (fun s => crossProduct s x) aligned]
  simp [p,crossProduct,basisVector,dot,Fin.sum_univ_three]
  ring

private theorem local_add_constant {f g : V → ℝ} {o : V}
    (near : ∀ᶠ z in 𝓝 o,DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z ∧ fderiv ℝ f z=fderiv ℝ g z) :
    ∃ b : ℝ,f =ᶠ[𝓝 o] fun x => g x+b := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨b,eq⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball o r).isPreconnected
    (fun _ hx => (h hx).1.differentiableWithinAt) (fun _ hx => (h hx).2.1.differentiableWithinAt)
    (fun _ hx => (h hx).2.2)
  exact ⟨b,Filter.mem_of_superset (Metric.ball_mem_nhds o hr) eq⟩

private theorem speed_diff (F : V → V) {x : V} (d : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun z => dot (F z) (F z)) x :=
  DifferentiableAt.sum fun i _ => (differentiableAt_pi.mp d i).mul (differentiableAt_pi.mp d i)

/-- On an actual volume-preserving chart with matched generators, the orbit
Gram entries are affine in the source area coordinate. No target orbit chart
or angular coordinate is an input. -/
theorem orbit_gram_affine (c : Chart) (iso : isochoric c) (g h : Generator 0) (v : V)
    (nv : v≠0) (aligned : g.spin=g.spin 2 • basisVector 2) (comm : h.rotation v=0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (paired : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    ∃ speed b m : ℝ,h.spin=speed • v ∧ ∀ᶠ x in 𝓝 c.base.coords,
      pulledMetric c ⟨x⟩ (g.field x) (g.field x)=2*speed*orbitArea g x+b ∧
      pulledMetric c ⟨x⟩ (g.field x) (basisVector 2)=m ∧
      pulledMetric c ⟨x⟩ (basisVector 2) (basisVector 2)=dot v v := by
  obtain ⟨speed,spin⟩ := parallel_spin h nv comm
  let f := placed c; let F := h.field ∘ f
  let o := c.base.coords
  have dh (z : V) : HasFDerivAt h.field h.rotation z := by
    simpa [Generator.field] using h.rotation.hasFDerivAt.add_const h.translation
  obtain ⟨N,op,mark,_,det⟩ := iso
  have same : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ (fun z => dot (F z) (F z)) x ∧
      DifferentiableAt ℝ (fun z => 2*speed*orbitArea g z) x ∧
      fderiv ℝ (fun z => dot (F z) (F z)) x = fderiv ℝ (fun z => 2*speed*orbitArea g z) x := by
    filter_upwards [ax,paired,c.openSource.mem_nhds c.hasBase,op.mem_nhds mark] with x a p hx hn
    have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
    have dF : HasFDerivAt F (h.rotation.comp (fderiv ℝ f x)) x := (dh (f x)).comp x df.hasFDerivAt
    have da : DifferentiableAt ℝ (orbitArea g) x := by unfold orbitArea; fun_prop
    refine ⟨speed_diff F dF.differentiableAt,da.const_mul _,?_⟩
    ext w
    have dd := Tilt.dot_derivative (fun _ => w) F F dF.differentiableAt dF.differentiableAt
    change fderiv ℝ (fun z => dot (F z) (F z)) x w=dot (fderiv ℝ F x w) (F x)+dot (F x) (fderiv ℝ F x w) at dd
    rw [dd,dF.fderiv,fderiv_const_mul da,ContinuousLinearMap.smul_apply,orbit_area_derivative g aligned]
    change dot (h.rotation (fderiv ℝ f x w)) (F x)+dot (F x) (h.rotation (fderiv ℝ f x w))=_
    rw [show dot (h.rotation (fderiv ℝ f x w)) (F x)=dot (F x) (h.rotation (fderiv ℝ f x w)) from dotProduct_comm _ _]
    change fderiv ℝ f x (basisVector 2)=v at a
    change fderiv ℝ f x (g.field x)=h.field (f x) at p
    have vol := triple_volume (jac f x) (g.field x) (basisVector 2) w
    rw [mat_action,mat_action,mat_action,p,a,show (jac f x).det=1 from det x hn,one_mul] at vol
    rw [h.rotation_eq_cross,spin,map_smul]
    change dotProduct (F x) (speed • crossProduct v (fderiv ℝ f x w)) + dotProduct (F x) (speed • crossProduct v (fderiv ℝ f x w))=_
    rw [dotProduct_smul]
    change speed*dot (h.field (f x)) (crossProduct v (fderiv ℝ f x w))+speed*dot (h.field (f x)) (crossProduct v (fderiv ℝ f x w))=_
    rw [vol]; simp only [smul_eq_mul]; ring
  obtain ⟨b,hb⟩ := local_add_constant same
  refine ⟨speed,b,dot h.translation v,spin,?_⟩
  filter_upwards [ax,paired,hb] with x a p eq
  have read (u w : V) : pulledMetric c ⟨x⟩ u w=dot (fderiv ℝ f x u) (fderiv ℝ f x w) := by
    change dot ((jac f x).mulVec u) ((jac f x).mulVec w)=_; rw [mat_action,mat_action]
  change fderiv ℝ f x (basisVector 2)=v at a
  change fderiv ℝ f x (g.field x)=h.field (f x) at p
  simp only [read,a,p]
  refine ⟨eq,?_,trivial⟩
  have sk := h.skew (f x) v
  rw [comm] at sk
  simp only [Generator.field,zero_smul,zero_add]
  change dotProduct (h.rotation (f x)+h.translation) v=_
  rw [add_dotProduct]
  have zero : dotProduct (h.rotation (f x)) v=0 := by
    change dotProduct _ _ + dotProduct _ 0=0 at sk; simpa using sk
  rw [zero,zero_add]; rfl

end
end Ericksen.OrbitPair
