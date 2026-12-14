import Ericksen.ProperRotationRank
import Ericksen.MeridianKillingKernel
import Ericksen.ListedCylinderTwists

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian Compatibility

/-- For any prescribed dilation rate, an actual kernel vector of the
measured four columns lifts to two matched Cartesian similarities at
that rate. The target velocity has the specified signed components. -/
theorem paired_similarity_of_measured_kernel {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (v : V) (a : ℝ)
    (ker : motionColumns d f.state (Fin.snoc v a)=0) :
    ∃ D E : Generator a,E.field f.point=∑ i,v i • eigenFrame d f.axes i f.point ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x) := by
  let e := eigenFrame d f.axes
  obtain ⟨P,mark,sub,sp,sys⟩ := f.system pos inj
  have grams (y) (hy : y∈P) := chart_grams f.chart d pos f.axes (sub hy) (sp _ hy).1 (sp _ hy).2
  have unit (i) := (pos i).ne'
  have conn := cartesian_connection sys.op e (measured e d) d unit sys.he
    (fun y hy => measured_brackets e d unit y (grams y hy).1) (fun y hy => (grams y hy).1)
  have motion := realize_frame_kernel f.chart d e sys conn sub unit (fun y hy => (grams y hy).1)
    (fun y hy => (grams y hy).2) mark (Fin.snoc v a) ker
  rw [show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last] at motion
  have cv (i b) : velocity e cartesianCoords i b = fun z => e i z b := by
    funext z; exact DFunLike.congr_fun (ContinuousLinearMap.proj b : V →L[ℝ] ℝ).hasFDerivAt.fderiv _
  obtain ⟨E,D,read,_,N,op,mem,_,law⟩ := generators_of_common_motion f.chart d unit e f.point _ a (by
    filter_upwards [sys.op.mem_nhds mark] with z hz
    exact ⟨by simpa only [cv] using (grams z hz).1,(grams z hz).2⟩) motion
  refine ⟨D,E,by simpa only [spatialPart,Fin.snoc_castSucc] using read,?_⟩
  let c := f.chart
  have df {x : V} (hx : x∈c.source) := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  filter_upwards [c.openSource.mem_nhds c.hasBase,(df c.hasBase).continuousAt.eventually (op.mem_nhds mem)] with x hx hn
  have back : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  have target := c.mapsTo _ hx
  have cancel : placed c ∘ inverseCoord c =ᶠ[𝓝 (placed c x)] id := Filter.mem_of_superset
    (c.openTarget.mem_nhds target) fun y hy => congrArg Current.coords (c.rightInv _ hy)
  have di := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds target)).differentiableAt (by simp)
  have jac := cancel.fderiv_eq (𝕜:=ℝ)
  have dfp : DifferentiableAt ℝ (placed c) (inverseCoord c (placed c x)) := back.symm ▸ df hx
  have dip : DifferentiableAt ℝ (inverseCoord c) (placed c x) := di
  rw [fderiv_comp _ dfp dip,back,fderiv_id] at jac
  have h := law _ hn
  change fderiv ℝ (inverseCoord c) (placed c x) (E.field (placed c x))=D.field (inverseCoord c (placed c x)) at h
  rw [back] at h
  change fderiv ℝ (placed c) x (D.field x)=_
  rw [←h]; exact DFunLike.congr_fun jac _

/-- The real column space with the weighted Euler direction added has
dimension three, and the three original columns modulo that Euler line
have rank two, whenever the original range is a plane missing Euler. -/
theorem transverse_euler_ranks (B : V →ₗ[ℝ] Vec 17) (E : Vec 17)
    (two : Module.finrank ℝ (LinearMap.range B)=2) (transverse : E∉LinearMap.range B) :
    let L := Submodule.span ℝ {E}
    Module.finrank ℝ (LinearMap.range B ⊔ L : Submodule ℝ (Vec 17))=3 ∧
      Module.finrank ℝ (LinearMap.range (L.mkQ.comp B))=2 := by
  intro L
  have nz : E≠0 := fun e => transverse (e ▸ (LinearMap.range B).zero_mem)
  have dis : Disjoint (LinearMap.range B) L := Submodule.disjoint_span_singleton_of_not_mem transverse
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range B) L
  rw [dis.eq_bot,finrank_bot,add_zero,two,show Module.finrank ℝ L=1 from finrank_span_singleton nz] at dim
  have ker : LinearMap.ker (L.mkQ.comp B)=LinearMap.ker B := by
    ext x
    change L.mkQ (B x)=0 ↔ B x=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun z => (Submodule.disjoint_def.mp dis) _ (show B x∈LinearMap.range B from ⟨x,rfl⟩) z,fun z => z ▸ L.zero_mem⟩
  have q := (L.mkQ.comp B).finrank_range_add_finrank_ker
  rw [ker,←B.finrank_range_add_finrank_ker] at q
  exact ⟨dim,(Nat.add_right_cancel q).trans two⟩

/-- On an off-axis pure rotation pair with nonzero spins, a nonzero
pressure slope in either body and at least one nonzero spatial twist
at the base, every matched Killing pair is proportional to the original
one and every matched similarity of common rate has rate zero. -/
theorem twisting_pure_pair_similarity_line {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (twist : ∃ i,principalTwist f.axes i f.point≠0) :
    Module.finrank ℝ (matchedKillingSpace f.chart)=1 ∧
    (∀ p∈matchedKillingSpace f.chart,∃ a : ℝ,p=a • (s.data,t.data)) ∧
    ∀ (a : ℝ) (D E : Generator a),(∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x)) → a=0 := by
  let R : matchedKillingSpace f.chart := ⟨(s.data,t.data),by
    change ∀ᶠ x in 𝓝 f.chart.base.coords,_
    simpa only [Generator.data_field] using push⟩
  have nz : R≠0 := fun h => ns (congrArg (fun v : matchedKillingSpace f.chart => v.val.1.1) h)
  have positive : 0<Module.finrank ℝ (matchedKillingSpace f.chart) := by
    letI : Nontrivial (matchedKillingSpace f.chart) := ⟨R,0,nz⟩
    exact Module.finrank_pos
  have dim : Module.finrank ℝ (matchedKillingSpace f.chart)=1 := by
    by_contra! ne
    obtain ⟨m⟩ := cylinder_of_matched_killing_rank f pos inj s t ns nt ps pt off push slope (by omega)
    obtain ⟨i,hi⟩ := twist
    exact hi (listed_logCylinder_twists_at_mark f inj m.listed i)
  refine ⟨dim,?_,?_⟩
  · intro p hp
    obtain ⟨a,eq⟩ := (finrank_eq_one_iff_of_nonzero' R nz).mp dim ⟨p,hp⟩
    exact ⟨a,congrArg Subtype.val eq.symm⟩
  · intro a D E hmatch
    by_contra ne
    have bad := proper_similarity_forces_second_killing f pos inj D E s t ne ns off hmatch push
    omega

/-- At that same physical mark, the Euler vector is transverse to the
three determining columns. Their span has dimension two, the augmented
span has dimension three, and their image modulo Euler has dimension two.
The rotation kernel vector is constructed in the measured material ruler. -/
theorem twisting_pure_pair_state_ranks {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (twist : ∃ i,principalTwist f.axes i f.point≠0) :
    let B := killingColumns d f.state
    let E := euler f.state
    let L := Submodule.span ℝ {E}
    E ∉ LinearMap.range B ∧ Module.finrank ℝ (LinearMap.range B)=2 ∧
      Module.finrank ℝ (LinearMap.range B ⊔ L : Submodule ℝ (Vec 17))=3 ∧ Module.finrank ℝ (LinearMap.range (L.mkQ.comp B))=2 := by
  intro B E L
  have line := twisting_pure_pair_similarity_line f pos inj s t ns nt ps pt off push slope twist
  have transverse : E∉LinearMap.range B := by
    rintro ⟨v,hv⟩
    have kernel : motionColumns d f.state (Fin.snoc v (-1))=0 := by
      ext i
      have e := congrFun hv i
      change motionColumns d f.state (Fin.snoc v 0) i=euler f.state i at e
      simp only [motionColumns,Fin.snoc_castSucc,show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last,euler,zero_mul,add_zero] at e ⊢
      change _+_ = (0:ℝ)
      linarith only [e]
    obtain ⟨D,F,_,hmatch⟩ := paired_similarity_of_measured_kernel f pos inj v (-1) kernel
    exact (by norm_num : (-1:ℝ)≠0) (line.2.2 _ D F hmatch)
  let A := (radiusRulers f 1 0).2.2.1
  let v := rulerCoords (fun _ => 1) A (s.field f.chart.base.coords)
  have expansion : s.field f.chart.base.coords=∑ i,v i • A i :=
    (ruler_expansion _ _ (radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1 (fun _ => one_ne_zero) _).symm
  have nz : v≠0 := by intro hv; rw [hv] at expansion; exact off (by simpa using expansion)
  have kernel := physical_meridian_killing_kernel f s t v 1 zero_lt_one pos inj push expansion
  have actual : motionColumns d f.state (Fin.snoc v 0)=0 := by
    simpa [show dilation 1 f.state=f.state by ext i; simp [dilation]] using kernel
  have none : ¬Nonempty (MarkedCylinder f.chart) := by
    rintro ⟨m⟩; obtain ⟨i,hi⟩ := twist; exact hi (listed_logCylinder_twists_at_mark f inj m.listed i)
  have rank := (rank_two_without_cylinder f pos inj s t ns nt ps pt off push slope none v nz actual).2
  exact ⟨transverse,rank,transverse_euler_ranks B E rank transverse⟩

end
end Ericksen.Plane
