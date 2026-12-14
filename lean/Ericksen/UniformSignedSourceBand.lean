import Ericksen.SignedSourceBlowdown
import Ericksen.SourceMarkBracketCap
import Ericksen.ScrewCoreClassification

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The signed core of a based material band has actual calibrated cylinder
subsequential limits along every escaping sequence of source labels. Both
pressure readings, signs and normalized source radii belong to the same
physical representatives throughout. -/
theorem based_band_signed_cluster_data {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) {s t : Generator 0} (ss : s.spin≠0)
    (ts : t.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z) :
    let G := dot s.spin s.spin
    let H := dot t.spin t.spin
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    finiteLimitData (fun u : Domain 0=>fun i=>z (u.val 1) (u.val 0) (.inl i))
      {v | cylinderWitnessMark d G H k l v ∧ ∃ i : Fin 3,l= -(d i*k) ∧
        readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)} := by
  intro G H k l u far
  have spectrum : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',sub_ne_zero.mpr (inj.ne (by decide)),
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  have iso := fixed_spectrum_isolated_brackets d spectrum
  obtain ⟨K,M,pm,cap⟩ := source_mark_bracket_cap iso pos inj s t ss ts k l
  obtain ⟨ρ,pr,ext⟩ := escaping_screw_velocity_limit iso pos inj s t ss ts pm
  choose h base motion fs bs agree using fun n=>band.2 (u n).val (u n).property
  let r := fun n=>(u n).val 0
  have speed (n) : speedSq s (h n).chart.base.coords=pitchSquare s+G*(r n)^2 := by
    rw [axis_speed_profile s ss axis,base,(m.coordinate_readings (u n).property _).2]
  obtain ⟨L⟩ := ext h r k l (fun n=>(u n).property) far speed ((far.eventually_gt_atTop K).mono
    fun n hn=>cap (h n) (r n) hn (motion n) (fs n) (bs n) (speed n)) (fun n=>⟨motion n,fs n,bs n⟩)
  refine ⟨_,screw_limit_signed_candidate L bound,L.index,L.subsequence,?_⟩
  apply (screw_limit_signed_mark L pr (fun n=>(u n).property)).congr
  intro n; funext i
  exact (congrFun ((agree (L.index n)).self_of_nhds.trans (measured_screw_germ_mark _ _ _ _)) (.inl i)).symm

/-- The complete signed band on the positive material half-plane converges
uniformly over all real heights to the zero-pitch extension of an actual
pure cylinder mark. Its block label also gives the original inverse slope. -/
theorem based_band_uniform_cylinder_limit {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (bound : DimensionBound d) {s t : Generator 0} (ss : s.spin≠0)
    (ts : t.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z) :
    let G := dot s.spin s.spin
    let H := dot t.spin t.spin
    let k := forceSlope (placed f.chart) s f.chart.base.coords
    let l := forceSlope (inverseCoord f.chart) t f.point
    ∃ v,cylinderWitnessMark d G H k l v ∧
      (∃ i : Fin 3,l= -(d i*k) ∧ readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)) ∧
      uniformRadialLimit univ z (Sum.elim v (fun _=>0)) := by
  intro G H k l
  let X : C(Domain 0,AugmentedIndex → ℝ) := ⟨_,continuous_iff_continuousAt.mpr fun u=>continuousAt_pi.mpr fun i=>
    (continuous_apply (.inl i)).continuousAt.comp
      ((based_screw_band_jets band pos inj u.property).1.continuousAt.comp continuous_subtype_val.continuousAt)⟩
  have data := based_band_signed_cluster_data pos inj bound ss ts axis band
  let F := {v | cylinderWitnessMark d G H k l v ∧ ∃ i : Fin 3,l= -(d i*k) ∧
    readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i)}
  have finiteF : F.Finite := (finite_signed_cylinder_cores pos inj G H k l).subset
    (fun _ ⟨actual,i,_,jet⟩=>⟨witnessedMark_actual actual,i,jet⟩)
  obtain ⟨v,⟨actual,cal⟩,lim⟩ := uniform_exterior_limit X finiteF data
  refine ⟨v,actual,cal,(based_limit_iff_core_entries band v).mpr ?_⟩
  intro i W hW
  obtain ⟨ε,pe,sub⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨B,test⟩ := lim ε pe
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop B] with r pr high
  intro j _
  exact sub ((dist_pi_lt_iff pe).mp (test (⟨![r,j],pr⟩ : Domain 0) high) i)

end
end Ericksen.Plane.CylinderModes
