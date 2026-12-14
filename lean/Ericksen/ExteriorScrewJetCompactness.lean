import Ericksen.UniformPhysicalScrewTensor
import Ericksen.ScrewVelocityWords
import Ericksen.ScrewBasisOrientation
import Ericksen.BidirectionalScrewEscape

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- A common subsequential limit along arbitrary escaping labels and arbitrary
representatives gives a uniform bound for every representative beyond one radius. -/
theorem uniform_witnessed_exterior {r : ℝ} {X Y : Type*} [PseudoMetricSpace Y]
    (W : Domain r → X → Prop) (F : Domain r → X → Y) (a : Y)
    (compact : ∀ (u : ℕ → Domain r) (h : ℕ → X), (∀ n,W (u n) (h n)) →
      Tendsto (fun n=>(u n).val 0) atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n=>F (u (φ n)) (h (φ n))) atTop (𝓝 a)) :
    ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u h,W u h → R≤u.val 0 → dist (F u h) a<ε := by
  intro ε ep
  classical
  by_contra absent
  push_neg at absent
  choose u h mem high bad using fun n : ℕ=>absent (n:ℝ)
  have escape : Tendsto (fun n=>(u n).val 0) atTop atTop :=
    tendsto_atTop_mono high tendsto_natCast_atTop_atTop
  obtain ⟨φ,_,conv⟩ := compact u h mem escape
  obtain ⟨n,close⟩ := (Metric.tendsto_nhds.mp conv ε ep).exists
  exact (not_lt_of_ge (bad (φ n))) close

/-- The actual orthonormal screw triads converge along precisely the same
subsequence of radii as the velocities and all ruler jets. -/
theorem screw_limit_directions_tendsto {d : V} {h : ℕ → BasedFrame d} {δ : ℕ → ℝ}
    {s t : Generator 0} {k l ρ : ℝ} (L : ScrewVelocityLimit h δ s t k l ρ)
    (far : Tendsto δ atTop atTop) :
    Tendsto (fun n=>screwBasis s (screwTangentialVelocity s (h (L.index n)).chart.base.coords (δ (L.index n))))
      atTop (𝓝 (screwBasis L.mark.source (screwTangentialVelocity L.mark.source L.mark.frame.chart.base.coords 1))) := by
  have large := far.comp L.subsequence.tendsto_atTop
  have decay := (tendsto_inv_atTop_zero.comp large).smul_const (screwAxialDrift s)
  have v : Tendsto (fun n=>screwTangentialVelocity s (h (L.index n)).chart.base.coords (δ (L.index n)))
      atTop (𝓝 L.mark.source.translation) := by
    simpa only [screwTangentialVelocity,smul_sub,radiusGenerator,Function.comp_apply,zero_smul,sub_zero]
      using L.sourceVelocity.sub decay
  have ct : Continuous (screwBasis s) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.smul s.rotation.continuous
    · exact continuous_const.smul continuous_id
    · exact continuous_const
  have same : screwTangentialVelocity L.mark.source L.mark.frame.chart.base.coords 1=L.mark.source.translation := by
    simp [screwTangentialVelocity,screwAxialDrift,L.mark.sourcePure,L.sourceOrigin,Generator.field]
  rw [same,show screwBasis L.mark.source L.mark.source.translation=screwBasis s L.mark.source.translation by
    unfold screwBasis;rw [L.sourceSpin,L.sourceRotation]]
  exact ct.continuousAt.tendsto.comp v

/-- Uniformity of the degree-zero observable pins the physical Gram at the
center of every joint screw limit, including limits from different witnesses. -/
theorem escaping_screw_mark_value {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    {P : Mat} (uniform : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → dist (A.gramMap u) P<ε)
    (u : ℕ → Domain r) (h : ℕ → BasedFrame d) (mem : ∀ n,ExteriorWitness g s t m A.sectionMap (u n) (h n))
    (far : Tendsto (fun n=>(u n).val 0) atTop atTop)
    (esc : Tendsto (fun n=>Real.sqrt (orbitRadiusSq s A.sourceCenter (h n).chart.base.coords)) atTop atTop)
    (L : ScrewVelocityLimit h (fun n=>Real.sqrt (orbitRadiusSq s A.sourceCenter (h n).chart.base.coords))
      s t (forceSlope (placed g.chart) s g.chart.base.coords) (forceSlope (inverseCoord g.chart) t g.point) A.boxRadius) :
    physicalScrewGram L.mark.frame L.mark.source 1=P := by
  have cv : Tendsto (fun n=>A.gramMap (u (L.index n))) atTop (𝓝 P) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨R,close⟩ := uniform ε ep
    exact ((far.comp L.subsequence.tendsto_atTop).eventually_ge_atTop R).mono fun n hn=>close _ hn
  have actual := screw_limit_gram_converges L A.positive esc
  apply tendsto_nhds_unique (actual.congr' ?_) cv
  filter_upwards [(esc.comp L.subsequence.tendsto_atTop).eventually_ge_atTop 1] with n hn
  rw [A.reads _ _ (mem (L.index n))]
  exact congrArg (physicalScrewGram _ _) (max_eq_right hn).symm

end
end Ericksen.Plane.CylinderModes
