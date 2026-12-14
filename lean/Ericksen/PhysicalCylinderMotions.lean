import Ericksen.CylinderRadiusFibre
import Ericksen.InverseMotionTransfer

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- Orthogonality preserves the Cartesian pairing for either orientation. -/
theorem motion_column_pair (φ : Motion) (v w : V) : dot (φ.Q.mulVec v) (φ.Q.mulVec w)=dot v w := by
  change dotProduct _ _=_
  rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,φ.orthogonal,one_mulVec];rfl

/-- Bilinear evaluation of the pullback metric in the actual chart. -/
theorem pull_metric_reading {f : V → V} {x : V} (df : DifferentiableAt ℝ f x) (v w : V) :
    dot v ((pullMetric f x).mulVec w)=dot (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  unfold pullMetric;rw [chartJac_eq df,←mat_action,←mat_action]
  change dotProduct _ _=dotProduct _ _
  rw [←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]

/-- Matching the strain invariant and transporting its unit director
suffice for preservation of the actual inverse metric at two points. -/
theorem director_motion_preserves_metric {c : Chart} {x y : V} (φ : Motion)
    (hx : x∈c.target) (hy : y∈c.target) {s : ℝ} (ns : s≠0) {n : V} (unit : dot n n=1)
    (one : spatialB c x=axialTensor s (s⁻¹^2-s) n)
    (two : spatialB c y=axialTensor s (s⁻¹^2-s) (φ.Q.mulVec n)) :
    φ.Q.transpose*pullMetric (inverseCoord c) y*φ.Q=pullMetric (inverseCoord c) x := by
  let f:=inverseCoord c
  have df (a : V) (ha : a∈c.target) : DifferentiableAt ℝ f a:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds ha)).differentiableAt (by decide)
  have law (v w : V) : dot v ((φ.Q.transpose*pullMetric f y*φ.Q).mulVec w)=dot v ((pullMetric f x).mulVec w) := by
    have tr (A : Mat) : dot v (φ.Q.transpose.mulVec (A.mulVec (φ.Q.mulVec w)))=
        dot (φ.Q.mulVec v) (A.mulVec (φ.Q.mulVec w)):=by
      change dotProduct _ _=dotProduct _ _
      rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
    rw [←mulVec_mulVec,←mulVec_mulVec,tr,pull_metric_reading (df y hy),pull_metric_reading (df x hx)]
    rw [physical_inverse_director_metric c hx ns unit one,physical_inverse_director_metric c hy ns ((motion_column_pair φ n n).trans unit) two]
    simp only [motion_column_pair]
  ext i j
  have e:=law (basisVector i) (basisVector j)
  simpa [basisVector,dot,mulVec,dotProduct] using e

/-- A finite rigid motion preserves the oriented translation and rotation
columns of a given physical axis. -/
def preservesCylinderColumns (φ : Motion) (Z C : V) : Prop :=
  φ.Q.mulVec Z=Z ∧ ∀ x,cylinderTurn Z C (φ.act x)=φ.Q.mulVec (cylinderTurn Z C x)

/-- On a single open neighborhood every admissible coaxial motion carries
the actual inverse metric into itself wherever both endpoints belong to
the neighborhood. The neighborhood is chosen before the motion. -/
theorem physical_cylinder_metric_action {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (U : Set V),dot Z Z=1 ∧ IsOpen U ∧ z∈U ∧ U⊆c.target ∧
      (∀ x∈U,0<dot (cylinderTurn Z C x) (cylinderTurn Z C x)) ∧
      (∀ x∈U,∃ a b : ℝ,m x=a • Z+b • cylinderTurn Z C x) ∧
      ∀ φ : Motion,preservesCylinderColumns φ Z C → ∀ x∈U,φ.act x∈U →
        u (φ.act x)=u x ∧ m (φ.act x)=φ.Q.mulVec (m x) ∧
        φ.Q.transpose*pullMetric (inverseCoord c) (φ.act x)*φ.Q=pullMetric (inverseCoord c) x := by
  obtain ⟨Z,C,a,b,ρ,zz,data⟩:=physical_cylinder_director_profiles patch
  let W:=cylinderTurn Z C
  have radial : ∀ᶠ x in 𝓝 z,dot (W x) (W x)=(ρ (u x))^2 ∧ ρ (u x)≠0 := by
    filter_upwards [data] with x h
    obtain ⟨t,e⟩:=h.2.2.2.1
    exact ⟨cylinderTurn_length zz h.2.2.1 h.2.1 e,h.1⟩
  have pos (x) (h : dot (W x) (W x)=(ρ (u x))^2 ∧ ρ (u x)≠0) : 0<dot (W x) (W x):=h.1 ▸ sq_pos_of_ne_zero h.2
  obtain ⟨U,op,hz,fib⟩:=regular_radius_fibres (h:=fun s=>(ρ s)^2) patch (radial.mono fun _ h=>h.1) (pos _ radial.self_of_nhds).ne'
  obtain ⟨S,sub,os,hs⟩:=mem_nhds_iff.mp (Filter.Eventually.and (p:=fun x=>x∈U) (op.mem_nhds hz) (Filter.Eventually.and (p:=fun x=>x∈c.target) (c.openTarget.mem_nhds patch.1) (data.and (radial.and patch.2.2.2.2))))
  refine ⟨Z,C,S,zz,os,hs,fun _ h=>(sub h).2.1,fun _ h=>pos _ (sub h).2.2.2.1,fun x h=>⟨a (u x),b (u x),(sub h).2.2.1.2.2.2.2⟩,?_⟩
  intro φ hf x hx hy
  have eq:=fib _ (sub hy).1 _ (sub hx).1 ((congrArg₂ dot (hf.2 x) (hf.2 x)).trans (motion_column_pair φ _ _))
  have column : m (φ.act x)=φ.Q.mulVec (m x):=by
    rw [(sub hy).2.2.1.2.2.2.2,(sub hx).2.2.1.2.2.2.2,eq,mulVec_add,mulVec_smul,mulVec_smul,hf.1]
    exact congrArg (fun v=>a (u x) • Z+b (u x) • v) (hf.2 x)
  have px := (sub hx).2.2.2.2;have py:=(sub hy).2.2.2.2
  exact ⟨eq,column,director_motion_preserves_metric φ (sub hx).2.1 (sub hy).2.1 px.1.ne' px.2.2.1 px.2.2.2.2.1
    (by simpa only [eq,column] using py.2.2.2.2.1)⟩

/-- Two rigid motions agreeing on an open germ agree in both their
linear and translation parts, hence everywhere. -/
theorem rigid_motion_germ_unique {φ ψ : Motion} {x : V} (e : φ.act =ᶠ[𝓝 x] ψ.act) : φ=ψ := by
  have q : φ.Q=ψ.Q:=by
    rw [←φ.jac_act x,←ψ.jac_act x]
    ext i j;exact congrArg (fun L : V →L[ℝ] V=>L (basisVector j) i) (e.fderiv_eq (𝕜:=ℝ))
  have h:=e.self_of_nhds
  change φ.Q.mulVec x+φ.offset=ψ.Q.mulVec x+ψ.offset at h
  rw [q] at h
  have off:=add_left_cancel h
  cases φ;cases ψ;congr

/-- The two symmetry columns act by unique reference motions at every
admissible base point. This is a statement about the actual placement. -/
theorem physical_cylinder_inverse_motions {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (U : Set V),dot Z Z=1 ∧ IsOpen U ∧ z∈U ∧ (∀ x∈U,0<dot (cylinderTurn Z C x) (cylinderTurn Z C x)) ∧
      ∀ φ : Motion,preservesCylinderColumns φ Z C → ∀ x∈U,φ.act x∈U → ∃! ψ : Motion,
        inverseCoord c ∘ φ.act ∘ placed c =ᶠ[𝓝 (inverseCoord c x)] ψ.act := by
  obtain ⟨Z,C,U,zz,op,mark,sub,rad,_,action⟩:=physical_cylinder_metric_action patch
  refine ⟨Z,C,U,zz,op,mark,rad,?_⟩
  intro φ hf x hx hy
  have near:=(Filter.Eventually.and (p:=fun y=>y∈U) (q:=fun y=>φ.act y∈U) (op.mem_nhds hx) ((φ.act_deriv x).continuousAt.eventually (op.mem_nhds hy)))
  obtain ⟨ψ,e,_⟩:=inverse_motion_of_preserved_metric φ (sub hx) (sub hy) (near.mono fun y h=>(action φ hf y h.1 h.2).2.2)
  exact ⟨ψ,e,fun _ f=>rigid_motion_germ_unique (f.symm.trans e)⟩
end
end Ericksen.Variable
