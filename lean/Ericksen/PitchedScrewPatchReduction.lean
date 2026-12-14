import Ericksen.CartesianStationaryStrain
import Ericksen.ExteriorStationaryScrew
import Ericksen.ScrewPitchCalibration
import Ericksen.UniformPhysicalScrewJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Phase Cartesian ScrewExterior AmbientGerm

/-- Any physical representative of the based exterior is a valid test,
at arbitrary target radius and axial label. The first derivatives refer
to its full Cartesian germ in the original unscaled coordinates. -/
theorem cylinder_iff_exterior_six_entries {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch f s t)
    {r : ℝ} {q : V} {m : PhysicalMeridian t q f.point} {base : r<m.radius}
    (A : PhysicalScrewTail f s t m base) (u : Domain r) (h : BasedFrame d)
    (witness : ExteriorWitness f s t m A.sectionMap u h) :
    Nonempty (MarkedCylinder f.chart) ↔ ∀ᶠ x in 𝓝 h.chart.base.coords,∀ i j : Fin 3,i≤j →
      fderiv ℝ (fun z => pullMetric (placed h.chart) z i j) x s.spin=0 := by
  rw [←material_stationary_iff_six_entries]
  have point : h.point=meridianMark m (A.sectionMap u).base := by rw [A.over]; exact witness.1
  have rep := witness.2.2.2.2
  refine ⟨fun ⟨c⟩ => ?_,cylinder_of_exterior_stationary_representative f pos inj s t ss push m base
    A.sectionMap A.begins u h point rep⟩
  obtain ⟨b,forward⟩ := cylinder_translates_matched_spin f inj c s t push
  let o := meridianBase m base
  have an : AnalyticAt ℝ (inverseCoord f.chart) (meridianMark m o) := by
    rw [meridianMark_base]; exact inverse_analytic_at_mark (isolated_both_rulers pos inj).1 pos inj f
  have orig : inverseTranslationGerm (A.sectionMap o) b s.spin := by
    rw [A.begins]
    have mem := (sheet_graph (inverseCoord f.chart) an (inverseCoord f.chart) univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
    apply (inverse_translation_rep _ _ _ _ mem.2).mpr
    simpa only [sheet_base,meridianMark_base,o] using (forward_inverse_translation _ _ _).mp forward
  let path : C(unitInterval,Domain r) := ⟨fun v=>straight o v u,
    (straight_continuous o).comp (continuous_id.prodMk continuous_const)⟩
  have start : path 0=o := straight_start o u
  have finish : path 1=u := straight_finish o u
  have atU := inverse_translation_on_connected_family (meridianMark_continuous m r)
    (A.sectionMap.comp path) 0 1 b s.spin (by simpa only [ContinuousMap.comp_apply,start] using orig)
  change inverseTranslationGerm (A.sectionMap (path 1)) b s.spin at atU
  rw [finish] at atU
  have back := (inverse_translation_rep _ _ _ _ rep.2).mp atU
  rw [←point] at back
  exact material_stationary_of_translation _ _ b ((forward_inverse_translation _ _ _).mpr back)

/-- The remaining outward implication on the already calibrated physical
tail. One representative suffices, and the hypothesis retains the uniform
all-orders limit, signed eigenframe, pressure reading and both actual pitches. -/
def pitchedTailPatch : Prop :=
  ∀ {d : V} (f : BasedFrame d), (∀ i,0<d i) → Function.Injective d → DimensionBound d →
    ∀ (s t : Generator 0),s.spin≠0 → t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t → forwardMatch f s t →
    ∀ {q : V} (m : PhysicalMeridian t q f.point),t.rotation (t.field q)=0 →
    ∀ (A : PhysicalScrewTail f s t m m.positive) (j : Fin 3),
      let k := forceSlope (placed f.chart) s f.chart.base.coords
      let P := screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j
      forceSlope (inverseCoord f.chart) t f.point= -(d j*k) →
      UniformPhysicalScrewJets A P → Nonempty (ExteriorMaterialEigenframe d A.gramMap P) →
      ∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧
        ∀ᶠ x in 𝓝 h.chart.base.coords,∀ i j : Fin 3,i≤j →
          fderiv ℝ (fun z => pullMetric (placed h.chart) z i j) x s.spin=0

/-- The calibrated one-patch problem is equivalent to the complete original
local pitched-cylinder assertion, including starting marks on the axis. -/
theorem pitched_tail_patch_iff_classification : pitchedTailPatch ↔
    ∀ {d : V} (f : BasedFrame d), (∀ i,0<d i) → Function.Injective d → DimensionBound d →
      ∀ s t : Generator 0,s.spin≠0 → t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t →
        forwardMatch f s t → Nonempty (MarkedCylinder f.chart) := by
  constructor
  · intro patch d f pos inj bound s t ss ts ps pt push
    obtain ⟨q,axis,_,_⟩ := angular_speed_profile t ts
    obtain ⟨g,pm,off,_,_,ret⟩ := off_axis_cylinder_returns f pos inj s t ss push q
    obtain ⟨m⟩ := physical_meridian_exists t q g.point ts off
    obtain ⟨A,j,slopes,jets,frame⟩ := physical_exterior_uniform_jets g pos inj s t ss ts m axis pm
      (le_refl 0) m.positive (Or.inl bound)
    obtain ⟨u,h,mem,zero⟩ := patch g pos inj bound s t ss ts ps pt pm m axis A j slopes jets frame
    exact ret ((cylinder_iff_exterior_six_entries g pos inj s t ss pm A u h mem).mpr zero)
  · intro all d f pos inj bound s t ss ts ps pt pm q m _ A _ _ _ _ _ _
    let u := meridianBase m m.positive
    obtain ⟨h,point,motion,k,l,rep⟩ := A.physical u
    have mem : ExteriorWitness f s t m A.sectionMap u h := ⟨(A.over u) ▸ point,motion,k,l,rep⟩
    exact ⟨u,h,mem,(cylinder_iff_exterior_six_entries f pos inj s t ss pm A u h mem).mp
      (all f pos inj bound s t ss ts ps pt pm)⟩

end
end Ericksen.Plane.CylinderModes
