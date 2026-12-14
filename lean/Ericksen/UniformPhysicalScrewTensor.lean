import Ericksen.ScrewExteriorUniform
import Ericksen.CalibratedScrewLimit
import Ericksen.SectionScrewGram
import Ericksen.LocalAngularBlowdown

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior AmbientGerm
/-- The entrywise supremum metric used for uniform convergence of material
strain matrices and their ordered eigenframes. -/
abbrev exteriorMatrixMetric : MetricSpace Mat := inferInstanceAs (MetricSpace (Fin 3 → Fin 3 → ℝ))

attribute [local instance] exteriorMatrixMetric

/-- One actual based inverse section, with common-ball compactness and the
continuous measured material tensor in the oriented screw frame. All physical
representatives and all escaping target labels use this same section. -/
structure PhysicalScrewTail {d : V} {r : ℝ} (g : BasedFrame d) (s t : Generator 0)
    {q : V} (m : PhysicalMeridian t q g.point) (base : r<m.radius) where
  sourceCenter : V
  boxRadius : ℝ
  sectionMap : C(Domain r,AmbientGerm (meridianMark m (r:=r)))
  begins : sectionMap (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base)
  over : ∀ u,(sectionMap u).base=u
  physical : ∀ u,PhysicallyRepresented g s t m (sectionMap u)
  bracketBound : ExteriorTailBound g s t m sectionMap
  center : s.rotation (s.field sourceCenter)=0
  positive : 0<boxRadius
  gramMap : C(Domain r,Mat)
  reads : ∀ u h,ExteriorWitness g s t m sectionMap u h →
    gramMap u=physicalScrewGram h s (max 1 (Real.sqrt (orbitRadiusSq s sourceCenter h.chart.base.coords)))
  extract : ∀ (u : ℕ → Domain r) (h : ℕ → BasedFrame d),
    (∀ n,ExteriorWitness g s t m sectionMap (u n) (h n)) → Tendsto (fun n=>(u n).val 0) atTop atTop →
    Nonempty (ScrewVelocityLimit h (fun n=>Real.sqrt (orbitRadiusSq s sourceCenter (h n).chart.base.coords))
      s t (forceSlope (placed g.chart) s g.chart.base.coords) (forceSlope (inverseCoord g.chart) t g.point) boxRadius)

/-- One physical germ produces all the section, continuity and joint compactness
data. No condition on either actual pitch or either pressure is required. -/
theorem physical_screw_tail_exists {d : V} {r : ℝ} (g : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) : Nonempty (PhysicalScrewTail g s t m base) := by
  obtain ⟨S,c,ρ,first,over,phys,bound,ctr,pρ,lim⟩ := based_velocity_limit_on_target_tail pos inj g s t ss ts m axis push hr base
  obtain ⟨C,read⟩ := exterior_material_screw_gram g s t c m S over phys
  exact ⟨⟨c,ρ,S,first,over,phys,bound,ctr,pρ,C,read,lim⟩⟩

/-- Every escaping label sequence has a subsequence of actual physical tensor
values converging to a candidate block, with the original squared spins and slopes. -/
theorem screw_tail_finite_candidates {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    (pos : ∀ i,0<d i) (ss : s.spin≠0) (ts : t.spin≠0) (axis : t.rotation (t.field q)=0) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) :
    let k := forceSlope (placed g.chart) s g.chart.base.coords
    let l := forceSlope (inverseCoord g.chart) t g.point
    finiteLimitData A.gramMap (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k '' {j | l= -(d j*k)}) := by
  intro k l u far
  choose h mem using fun n=>exterior_witness_exists g s t m A.sectionMap A.over A.physical (u n)
  let δ := fun n=>Real.sqrt (orbitRadiusSq s A.sourceCenter (h n).chart.base.coords)
  obtain ⟨escape,_,_,_⟩ := escaping_source_radii pos s t ss ts axis A.center m u h
    (fun n=>(mem n).1) (fun n=>(mem n).2.1) far
  obtain ⟨L⟩ := A.extract u h mem far
  obtain ⟨j,rate,cv⟩ := screw_limit_gram_candidate L A.positive escape eligible
  refine ⟨_,⟨j,rate,rfl⟩,L.index,L.subsequence,cv.congr' ?_⟩
  have large : Tendsto (δ ∘ L.index) atTop atTop := escape.comp L.subsequence.tendsto_atTop
  filter_upwards [large.eventually_ge_atTop 1] with n hn
  rw [A.reads _ _ (mem (L.index n))]
  exact congrArg (physicalScrewGram _ _) (max_eq_right hn).symm

/-- One axial spectral label selects the limiting physical material tensor
uniformly over all exterior target axial labels. Finite candidate enumeration
and realizability of escaping limits are established from the original germ. -/
theorem physical_exterior_uniform_tensor {d : V} {r : ℝ} (g : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) :
    let k := forceSlope (placed g.chart) s g.chart.base.coords
    let l := forceSlope (inverseCoord g.chart) t g.point
    ∃ (A : PhysicalScrewTail g s t m base) (j : Fin 3),l= -(d j*k) ∧
      ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 →
        dist (A.gramMap u) (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j)<ε := by
  intro k l
  obtain ⟨A⟩ := physical_screw_tail_exists g pos inj s t ss ts m axis push hr base
  obtain ⟨a,⟨j,rate,eq⟩,conv⟩ := uniform_exterior_limit A.gramMap ((Set.toFinite _).image _)
    (screw_tail_finite_candidates A pos ss ts axis eligible)
  exact ⟨A,j,rate,eq ▸ conv⟩

end
end Ericksen.Plane.CylinderModes
