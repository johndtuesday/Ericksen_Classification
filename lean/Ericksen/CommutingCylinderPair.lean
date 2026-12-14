import Ericksen.CylinderSymmetryDevelopment
import Ericksen.RelatedFieldBracket
import Ericksen.AxialKillingDirection
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
noncomputable section

/-- Finite pullback invariance on all pairs of admissible endpoints
develops the given one-parameter group to a single reference generator. -/
theorem develop_inverse_metric_flow {c : Chart} {G : Motion → Prop} {x : V} {U : Set V} (op : IsOpen U) (sub : U⊆c.target) (hx : x∈U)
    (pres : ∀ φ : Motion,G φ → ∀ y∈U,φ.act y∈U →
      φ.Q.transpose*pullMetric (inverseCoord c) (φ.act y)*φ.Q=pullMetric (inverseCoord c) y)
    (g : Generator 0) (col : ∀ t,G (flowMotion g t)) :
    ∃ h : KillingData,∀ᶠ y in 𝓝 x,fderiv ℝ (inverseCoord c) y (g.field y)=h.field (inverseCoord c y) := by
  let f:=inverseCoord c
  have sf {y : V} (hy : y∈U) : ContDiffAt ℝ 2 f y:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (sub hy))).of_le (by decide)
  obtain ⟨h,eq⟩:=inverse_killing_development (sub hx) g (show ∀ᶠ y in 𝓝 x,Ericksen.Tilt.kills (Ericksen.Tilt.derivativeMetric f) g.field y by
    filter_upwards [op.mem_nhds hx] with y hy
    apply killing_of_finite_metric_flow g (sf hy)
    have ht : Tendsto (fun t=>act g t y) (𝓝 0) (𝓝 y):=by simpa only [act_zero] using (act_time g 0 y).continuousAt.tendsto
    filter_upwards [ht.eventually (op.mem_nhds hy)] with t hm
    intro v w
    let φ:=flowMotion g t
    have eq:=pres φ (col t) y hy (by rwa [flowMotion_act])
    rw [flowMotion_act] at eq
    let M:=pullMetric f (act g t y)
    have pair : dot v ((φ.Q.transpose*M*φ.Q).mulVec w)=dot (φ.Q.mulVec v) (M.mulVec (φ.Q.mulVec w)):=by
      change dotProduct _ _=dotProduct _ _
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
    rw [show φ.Q.transpose*M*φ.Q=pullMetric f y from eq,pull_metric_reading ((sf hy).differentiableAt (by decide))] at pair
    change _=dot ((rotationMatrix g t).mulVec v) ((pullMetric f (act g t y)).mulVec ((rotationMatrix g t).mulVec w)) at pair
    rw [pull_metric_reading ((sf hm).differentiableAt (by decide)),matrix_action,matrix_action] at pair
    exact pair.symm)
  exact ⟨h.data,eq.mono fun y e=>e.trans (h.data_field _).symm⟩

/-- Specialize local flow development to a group preserving both cylindrical columns. -/
theorem develop_coaxial_flow {c : Chart} {Z C x : V} {U : Set V} (op : IsOpen U) (sub : U⊆c.target) (hx : x∈U)
    (pres : ∀ φ : Motion,preservesCylinderColumns φ Z C → ∀ y∈U,φ.act y∈U →
      φ.Q.transpose*pullMetric (inverseCoord c) (φ.act y)*φ.Q=pullMetric (inverseCoord c) y)
    (g : Generator 0) (col : ∀ t,preservesCylinderColumns (flowMotion g t) Z C) :
    ∃ h : KillingData,∀ᶠ y in 𝓝 x,fderiv ℝ (inverseCoord c) y (g.field y)=h.field (inverseCoord c y) :=
  develop_inverse_metric_flow op sub hx pres g col

/-- The inverse images of the axial and angular columns commute as
Euclidean Killing data. The Lie bracket is tested throughout an open
reference germ, so its spin and translation parts both vanish globally. -/
theorem inverse_cylinder_pair_commutes {c : Chart} {x Z C : V} (hx : x∈c.target) {A B : KillingData}
    (a : ∀ᶠ y in 𝓝 x,fderiv ℝ (inverseCoord c) y Z=A.field (inverseCoord c y))
    (b : ∀ᶠ y in 𝓝 x,fderiv ℝ (inverseCoord c) y (cylinderTurn Z C y)=B.field (inverseCoord c y)) :
    A.commutator B=0 := by
  let f:=inverseCoord c;let l:=placed c
  have sf {y : V} (hy : y∈c.target) : ContDiffAt ℝ 2 f y:=(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)
  have law : ∀ᶠ y in 𝓝 x,(A.commutator B).field (f y)=0:=by
    filter_upwards [eventually_eventually_nhds.mpr a,eventually_eventually_nhds.mpr b,c.openTarget.mem_nhds hx] with y ha hb hy
    have e:=bracket_of_related_fields f (fun _=>Z) (cylinderTurn Z C) A.field B.field y (sf hy)
      (differentiableAt_const Z) (cylinderTurn_jet Z C y).differentiableAt
      (A.field_derivative _).differentiableAt (B.field_derivative _).differentiableAt ha hb
    rw [(cylinderTurn_jet Z C y).fderiv,fderiv_const] at e
    rw [KillingData.commutator_field];change fderiv ℝ B.field (f y) (A.field (f y))-fderiv ℝ A.field (f y) (B.field (f y))=0
    simpa [LinearMap.coe_toContinuousLinearMap',cross_self] using e
  have h:=c.inverseMapsTo _ hx
  have back : l (f x)=x:=congrArg Current.coords (c.rightInv _ hx)
  have ht : Tendsto l (𝓝 (f x)) (𝓝 x):=by
    have t : Tendsto l (𝓝 (f x)) (𝓝 (l (f x))):=(c.smooth.contDiffAt (c.openSource.mem_nhds h)).continuousAt.tendsto
    rwa [back] at t
  apply killing_data_from_germ (x:=f x)
  filter_upwards [ht.eventually law,c.openSource.mem_nhds h] with y e hy
  have back' : f (l y)=y:=congrArg Material.coords (c.leftInv _ hy)
  change (A.commutator B).field (f (l y))=0 at e
  simpa only [back',KillingData.field,Prod.fst_zero,Prod.snd_zero,LinearMap.map_zero₂,zero_add] using e

/-- One fixed commuting reference pair represents both actual inverse
columns on the same physical germ, with nonzero radius and the original
director tangent to the orbits. -/
theorem physical_commuting_cylinder_pair {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∃ (Z C : V) (A B : KillingData),dot Z Z=1 ∧ A.commutator B=0 ∧
      ∀ᶠ x in 𝓝 z,0<dot (cylinderTurn Z C x) (cylinderTurn Z C x) ∧
        (∃ a b : ℝ,m x=a • Z+b • cylinderTurn Z C x) ∧
        fderiv ℝ (inverseCoord c) x Z=A.field (inverseCoord c x) ∧
        fderiv ℝ (inverseCoord c) x (cylinderTurn Z C x)=B.field (inverseCoord c x) := by
  obtain ⟨Z,C,U,zz,op,hz,sub,pos,tan,pres⟩:=physical_cylinder_metric_action patch
  have law:=fun φ hf x hx hy=>(pres φ hf x hx hy).2.2
  obtain ⟨A,ha⟩:=develop_coaxial_flow op sub hz law _ (axis_translation_preserves_columns Z C)
  obtain ⟨B,hb⟩:=develop_coaxial_flow op sub hz law _ (axis_rotation_preserves_columns Z C)
  simp only [KillingData.generator_field,KillingData.field,LinearMap.map_zero₂,zero_add] at ha
  simp only [sphere_rotation_field] at hb
  refine ⟨Z,C,A,B,zz,inverse_cylinder_pair_commutes patch.1 ha hb,?_⟩
  filter_upwards [op.mem_nhds hz,ha,hb] with x hx a b
  exact ⟨pos _ hx,tan _ hx,a,b⟩

/-- Simultaneous local equivariance of the actual inverse placement for
the axial and angular flows. Both times and the starting particle vary
on one neighborhood of the marked triple. -/
theorem inverse_cylinder_two_parameter_flow {c : Chart} {Z C z : V} (hz : z∈c.target) {A B : KillingData}
    (a : ∀ᶠ x in 𝓝 z,fderiv ℝ (inverseCoord c) x Z=A.field (inverseCoord c x))
    (b : ∀ᶠ x in 𝓝 z,fderiv ℝ (inverseCoord c) x (cylinderTurn Z C x)=B.field (inverseCoord c x)) :
    ∀ᶠ q : (V × ℝ) × ℝ in 𝓝 ((z,0),0),
      inverseCoord c (act (sphereRotation C Z) q.2 (q.1.1+q.1.2 • Z))=
        act B.generator q.2 (act A.generator q.1.2 (inverseCoord c q.1.1)) := by
  let T:=KillingData.generator ((0:V),Z)
  have df : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ (inverseCoord c) x:=by
    filter_upwards [c.openTarget.mem_nhds hz] with x hx;exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hx)).differentiableAt (by decide)
  have trans:=physical_flow_match T A.generator (inverseCoord c) (df.and (a.mono fun x h=>by simpa [T,KillingData.generator_field,KillingData.field] using h))
  have rot:=physical_flow_match (sphereRotation C Z) B.generator (inverseCoord c) (df.and (b.mono fun x h=>by simpa only [sphere_rotation_field,KillingData.generator_field,cylinderTurn] using h))
  have mapped : Continuous (fun q : (V × ℝ) × ℝ => (q.1.1+q.1.2 • Z,q.2)):=(continuous_fst.fst.add (continuous_fst.snd.smul continuous_const)).prodMk continuous_snd
  have ht : Tendsto (fun q : (V × ℝ) × ℝ => (q.1.1+q.1.2 • Z,q.2)) (𝓝 ((z,0),0)) (𝓝 (z,0)):=by simpa using mapped.tendsto ((z,0),0)
  filter_upwards [ht.eventually rot,(continuous_fst.tendsto ((z,(0:ℝ)),(0:ℝ))).eventually trans] with q r s
  simp only [T,axis_translation_flow] at s
  exact r.trans (congrArg (act B.generator q.2) s)
end
end Ericksen.Variable
