import Ericksen.CenteredMeridianDescent

namespace Ericksen.Plane
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- A normalized angular rate read directly from the two Cartesian spins. -/
def physicalAngularRatio (s t : Generator 0) :=
  Real.sqrt (dotProduct t.spin t.spin)/Real.sqrt (dotProduct s.spin s.spin)

private theorem reading_back {a : ℝ} {D : Generator a} {s : Generator 0}
    (S : CenteredSimilarityPose D s) (rate : a≠0) (x : V) :
    centeredOrbitReading D s rate x=cylindricalReading (S.pose.back x) := by
  simpa only [S.pose.act_back] using centered_orbit_reading_act S rate (S.pose.back x)

private theorem source_section_cont (p : SourcePose) (q : P) : ContinuousAt (p.act ∘ meridianEmbedding) q :=
  (Motion.act_deriv (⟨p.Q,p.unit,p.shift⟩ : Motion) _).continuousAt.comp (f:=meridianEmbedding) meridianEmbedding.continuous.continuousAt

/-- An intrinsic quotient agreement in Cartesian space recovers the
actual reposed meridian reading when restricted to its positive section. -/
theorem quotient_section_of_centered_agreement {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) (rate : a≠0) (f : V → V) (G : P → P)
    {p : P} (hr : 0<p 0)
    (agree : G ∘ centeredOrbitReading D s rate =ᶠ[𝓝 (S.pose.act (meridianEmbedding p))] centeredOrbitReading E t rate ∘ f) :
    G =ᶠ[𝓝 p] cylindricalReading ∘ posedPlacement S.pose T.pose f ∘ meridianEmbedding := by
  filter_upwards [(source_section_cont S.pose p).eventually agree,(continuousAt_apply (x:=p) (i:=0)).eventually (lt_mem_nhds hr)] with u eq hu
  change G (centeredOrbitReading D s rate (S.pose.act (meridianEmbedding u)))=centeredOrbitReading E t rate (f _) at eq
  rw [centered_reading_meridian S rate (le_of_lt hu),reading_back T rate] at eq
  exact eq

private theorem transport_descent {a : ℝ} {D E : Generator a} {s t : Generator 0}
    (S : CenteredSimilarityPose D s) (T : CenteredSimilarityPose E t) (rate : a≠0)
    (f : V → V) (G : P → P) {u : P}
    (desc : cylindricalReading ∘ posedPlacement S.pose T.pose f =ᶠ[𝓝 (meridianEmbedding u)] G ∘ cylindricalReading) :
    G ∘ centeredOrbitReading D s rate =ᶠ[𝓝 (S.pose.act (meridianEmbedding u))] centeredOrbitReading E t rate ∘ f := by
  let motion : Motion := ⟨S.pose.Q,S.pose.unit,S.pose.shift⟩
  have eq : Filter.map S.pose.act (𝓝 (meridianEmbedding u))=𝓝 (S.pose.act (meridianEmbedding u)) :=
    Motion.map_act motion _
  rw [←eq]
  change ∀ᶠ z in 𝓝 (meridianEmbedding u),G (centeredOrbitReading D s rate (S.pose.act z))=centeredOrbitReading E t rate (f (S.pose.act z))
  filter_upwards [desc] with z h
  rw [centered_orbit_reading_act,reading_back T rate]
  exact h.symm

private theorem marked_descent {d : V} {G : P → P} {k : ℝ} {p : P}
    (hr : 0<p 0) (m : RealizedMeridianMark d G k p) :
    cylindricalReading ∘ placed m.frame.chart =ᶠ[𝓝 (meridianEmbedding p)]
      (cylindricalReading ∘ placed m.frame.chart ∘ meridianEmbedding) ∘ cylindricalReading := by
  have df : ∀ᶠ z in 𝓝 m.frame.chart.base.coords,DifferentiableAt ℝ (placed m.frame.chart) z := by
    filter_upwards [m.frame.chart.openSource.mem_nhds m.frame.chart.hasBase] with z hz
    exact (m.frame.chart.smooth.contDiffAt (m.frame.chart.openSource.mem_nhds hz)).differentiableAt (by norm_num)
  have r := m.rotation
  rw [m.mark] at df r
  exact rotation_meridian_descent k hr df m.offAxis r

/-- The unique meridian quotient germ of the original off-axis physical
placement, in the source and target's intrinsic radius-height readings.
The function away from the marked meridian neighborhood is unrestricted. -/
theorem local_centered_quotient_unique {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {a : ℝ} (D E : Generator a) (s t : Generator 0) (rate : a≠0) (spin : s.spin≠0)
    (off : s.field f.chart.base.coords≠0) (rank : Module.finrank ℝ (matchedKillingSpace f.chart)=1)
    (sim : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (D.field z)=E.field (placed f.chart z))
    (rot : ∀ᶠ z in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) z (s.field z)=t.field (placed f.chart z)) :
    let x := f.chart.base.coords
    let p := centeredOrbitReading D s rate x
    ∃ G : P → P, G ∘ centeredOrbitReading D s rate =ᶠ[𝓝 x] centeredOrbitReading E t rate ∘ placed f.chart ∧
      ∀ H : P → P,H ∘ centeredOrbitReading D s rate =ᶠ[𝓝 x] centeredOrbitReading E t rate ∘ placed f.chart →
        H =ᶠ[𝓝 p] G := by
  intro x p
  obtain ⟨S,T,u,hu,mark,_,m,row,_⟩ := rank_one_realized_meridian_mark f pos inj D E s t rate spin off rank sim rot
  let F := posedPlacement S.pose T.pose (placed f.chart)
  let G := cylindricalReading ∘ F ∘ meridianEmbedding
  have uu : p=u := by change centeredOrbitReading D s rate x=u; rw [show x=S.pose.act (meridianEmbedding u) from mark.symm]; exact centered_reading_meridian S rate hu.le
  have desc := marked_descent hu m
  rw [row] at desc
  refine ⟨G,?_,?_⟩
  · have law := transport_descent S T rate (placed f.chart) G desc
    rwa [mark] at law
  · intro H law
    have h := quotient_section_of_centered_agreement S T rate (placed f.chart) H hu (by rwa [mark])
    simpa only [uu] using h

/-- A physical patch of a shared centered meridian, specified in the
original Cartesian charts. The rotation and similarity are unnormalized.
The shared quotient is required to reproduce their actual intrinsic
radius and height on the germ. -/
structure PhysicalSimilarityPatch (d : V) (G : P → P) (κ : ℝ) (p : P) where
  frame : BasedFrame d
  rate : ℝ
  proper_rate : rate≠0
  sourceSimilarity : Generator rate
  targetSimilarity : Generator rate
  sourceRotation : Generator 0
  targetRotation : Generator 0
  spin : sourceRotation.spin≠0
  off : sourceRotation.field frame.chart.base.coords≠0
  dimension : Module.finrank ℝ (matchedKillingSpace frame.chart)=1
  sim : ∀ᶠ z in 𝓝 frame.chart.base.coords,fderiv ℝ (placed frame.chart) z (sourceSimilarity.field z)=targetSimilarity.field (placed frame.chart z)
  rot : ∀ᶠ z in 𝓝 frame.chart.base.coords,fderiv ℝ (placed frame.chart) z (sourceRotation.field z)=targetRotation.field (placed frame.chart z)
  ratio : physicalAngularRatio sourceRotation targetRotation=κ
  mark : centeredOrbitReading sourceSimilarity sourceRotation proper_rate frame.chart.base.coords=p
  quotient : G ∘ centeredOrbitReading sourceSimilarity sourceRotation proper_rate =ᶠ[𝓝 frame.chart.base.coords]
    centeredOrbitReading targetSimilarity targetRotation proper_rate ∘ placed frame.chart

/-- An unnormalized rank-one physical patch provides a normalized
physical mark for the very same globally specified quotient and rate. -/
theorem physical_similarity_patch_realizes {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G : P → P} {κ : ℝ} {p : P} (b : PhysicalSimilarityPatch d G κ p) :
    0<κ ∧ Nonempty (RealizedMeridianMark d G κ p) := by
  obtain ⟨S,T,u,hr,mark,hk,m,row,_⟩ := rank_one_realized_meridian_mark b.frame pos inj b.sourceSimilarity b.targetSimilarity b.sourceRotation b.targetRotation b.proper_rate b.spin b.off b.dimension b.sim b.rot
  have atp : u=p := (centered_reading_meridian S b.proper_rate hr.le).symm.trans (mark.symm ▸ b.mark)
  have rate : pairedAngularRatio S T=κ := by simpa only [pairedAngularRatio,physicalAngularRatio,centered_pose_speed] using b.ratio
  have h := quotient_section_of_centered_agreement S T b.proper_rate _ G hr (mark.symm ▸ b.quotient)
  have same : G =ᶠ[𝓝 u] cylindricalReading ∘ placed m.frame.chart ∘ meridianEmbedding := row.symm ▸ h
  refine ⟨rate ▸ hk,?_⟩
  rw [←atp,←rate]
  exact ⟨{m with agreement:=same}⟩

/-- With an actual shared centered quotient the full meridian scale
conclusion follows from the unnormalized matched physical patches. -/
theorem unnormalized_meridian_scales {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G : P → P) (κ : ℝ) (ct : ContinuousOn G {p | 0≤p 0}) (one : InjOn G {p | 0≤p 0}) (center : G 0=0)
    (half : MapsTo G {p | 0≤p 0} {p | 0≤p 0}) (axis : ∀ z : ℝ,G ![0,z] 0=0)
    (patches : ∀ p : P,0<p 0 → Nonempty (PhysicalSimilarityPatch d G κ p)) :
    ∃ α : ℝ,0<α ∧ ∀ p : P,0≤p 0 → G p=![Real.sqrt α*p 0,p 1/(κ*α)] := by
  have h (p : P) (hp : 0<p 0) := physical_similarity_patch_realizes pos inj (patches p hp).some
  exact realized_meridian_scales G κ (h ![1,0] (by change (0:ℝ)<1; norm_num)).1 ct one center half axis (fun p hp => (h p hp).2)

end
end Ericksen.Plane
