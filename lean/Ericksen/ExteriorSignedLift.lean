import Ericksen.OrientedReadingCover

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility AmbientGerm

/-- The strain read from an inverse-germ section has a local oriented physical
diagonalizer near each represented label, with continuity at every nearby label. -/
theorem physical_strain_atlas {X : Type*} [TopologicalSpace X] {mark : X → V} (cm : Continuous mark)
    (S : C(X,AmbientGerm mark)) (section_ : ∀ u,(S u).base=u) (d : V) :
    ∃ B : X → Mat,∀ u (h : BasedFrame d),h.point=mark u → S u∈graph (inverseCoord h.chart) univ →
      ∀ᶠ v in 𝓝 u,ContinuousAt (fun z=>h.axes (mark z)) v ∧ OrientedReading d (B v) (h.axes (mark v)) := by
  have local_ (F G : V → V) (x : V) (eq : F=ᶠ[𝓝 x] G) : inverseStrain F x=inverseStrain G x:=by
    have J : jac F x=jac G x:=by unfold jac; rw [eq.fderiv_eq]
    simp only [inverseStrain,J]
  obtain ⟨B,read⟩:=local_reading_of_section S section_ inverseStrain local_
  refine ⟨B,?_⟩
  intro u h pt member
  have data : ∀ᶠ y in 𝓝 h.point,ContinuousAt h.axes y ∧
      OrientedReading d (inverseStrain (inverseCoord h.chart) y) (h.axes y) := by
    filter_upwards [h.frame,inverse_strain_germ h.chart h.inc.1] with y hf hb
    exact ⟨continuousAt_pi.mpr (fun a=>continuousAt_pi.mpr fun i=>(hf.2.2.2 a i).continuousAt),
      hf.1,hf.2.1,hb.2.trans hf.2.2.1⟩
  rw [pt] at data
  filter_upwards [cm.continuousAt.eventually data,read u _ member] with y hv hy
  exact ⟨hv.1.comp cm.continuousAt,hy ▸ hv.2⟩

/-- Every based, physically represented inverse section on the exterior admits
a single signed-axis lift. Each sign adjustment keeps the same chart, both
motions and both slopes. -/
theorem physical_signed_axis_lift {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (m : PhysicalMeridian t q g.point) {r : ℝ} (base : r<m.radius)
    (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (first : S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base))
    (sec_ : ∀ u,(S u).base=u) (reps : ∀ u,PhysicallyRepresented g s t m (S u)) :
    SignedAxisLift g s t m base S := by
  let b:=meridianBase m base
  let mark:=meridianMark m (r:=r)
  have cm : Continuous mark:=meridianMark_continuous m r
  obtain ⟨B,atlas⟩:=physical_strain_atlas cm S sec_ d
  have an : AnalyticAt ℝ (inverseCoord g.chart) (mark b):=by
    change AnalyticAt ℝ _ (meridianMark m (meridianBase m base))
    rw [meridianMark_base]; exact inverse_analytic_at_mark iso pos inj g
  have member : S b∈graph (inverseCoord g.chart) univ:=first ▸ (sheet_graph _ an _ univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
  choose h pt match_ fwd back inv using reps
  have point (u) : (h u).point=mark u:=by simpa only [sec_] using pt u
  have original:=atlas b g (meridianMark_base m base).symm member
  obtain ⟨Q,init,reading⟩:=global_ordered_frame inj B
    (fun u=>⟨_,atlas u (h u) (point u) (inv u)⟩) b (g.axes (mark b)) original.self_of_nhds.2
  refine ⟨Q,local_signed_identity inj B _ Q (original.mono fun _ k=>k.2) (Eventually.of_forall reading)
    original.self_of_nhds.1 Q.continuous.continuousAt init,?_⟩
  intro u
  have near:=atlas u (h u) (point u) (inv u)
  obtain ⟨σ,eq⟩:=local_fixed_sign inj B _ Q (near.mono fun _ k=>k.2) (Eventually.of_forall reading)
    near.self_of_nhds.1 Q.continuous.continuousAt
  exact ⟨resignFrame (h u) σ,point u,match_ u,fwd u,back u,inv u,eq⟩

/-- The actual based seventeen-component state is locally realized at every
exterior target label, including on the entire strictly positive meridian for r=0. -/
theorem physical_coherent_state {d} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) {q : V}
    (spin : t.spin≠0) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (m : PhysicalMeridian t q g.point) {r : ℝ} (hr : 0≤r) (base : r<m.radius) :
    ∃ T : P → Vec 17,
      T=ᶠ[𝓝 (![m.radius,0] : P)] (fun u=>chartMeridianState g (m.atCoord (u 0) (u 1))) ∧
      ∀ u : P,r<u 0 → ∃ h : BasedFrame d,h.point=m.atCoord (u 0) (u 1) ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord g.chart) t g.point ∧
        T=ᶠ[𝓝 u] (fun v=>chartMeridianState h (m.atCoord (v 0) (v 1))) :=
  coherent_state_of_axis_lift iso pos inj g s t spin axis push m hr base
    (physical_signed_axis_lift iso pos inj g s t m base)

end
end Ericksen.Plane.ScrewExterior
