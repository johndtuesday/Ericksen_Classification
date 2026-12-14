import Ericksen.ScrewVelocityLimit
import Ericksen.EscapingSourceRadii

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility Matrix AmbientGerm

/-- A joint velocity and ruler limit found on a subsequence is also a limit
of the original marked sequence, using the composite index for every entry. -/
theorem screw_velocity_limit_of_subsequence {d : V} {h : ℕ → BasedFrame d} {δ : ℕ → ℝ}
    {s t : Generator 0} {k l ρ : ℝ} {j : ℕ → ℕ} (incr : StrictMono j)
    (limit : ScrewVelocityLimit (h ∘ j) (δ ∘ j) s t k l ρ) :
    Nonempty (ScrewVelocityLimit h δ s t k l ρ) :=
  ⟨⟨j ∘ limit.index,limit.rulers,limit.mark,incr.comp limit.subsequence,limit.jets,
    limit.spatialOrigin,limit.sourceOrigin,limit.state,limit.inverse,limit.axes,limit.analytic,
    limit.unitRulers,limit.sourceRotation,limit.targetRotation,limit.sourceSpin,limit.targetSpin,
    limit.sourceVelocity,limit.targetVelocity,limit.unitSpeed,limit.forwardSlope,limit.inverseSlope⟩⟩

/-- One physically continued section and one common positive ball work for
all escaping target labels and all compatible representatives. The source
radii are read from those representatives; even marks on the source axis
early in the sequence are allowed. -/
theorem based_velocity_limit_on_target_tail {d r} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) :
    ∃ (S : C(Domain r,AmbientGerm (meridianMark m (r:=r)))) (c : V) (ρ : ℝ),
      S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base) ∧
      (∀ x,(S x).base=x) ∧ (∀ x,PhysicallyRepresented g s t m (S x)) ∧
      ExteriorTailBound g s t m S ∧ s.rotation (s.field c)=0 ∧ 0<ρ ∧
      ∀ (u : ℕ → Domain r) (h : ℕ → BasedFrame d),
        (∀ n,ExteriorWitness g s t m S (u n) (h n)) → Tendsto (fun n=>(u n).val 0) atTop atTop →
        Nonempty (ScrewVelocityLimit h (fun n=>Real.sqrt (orbitRadiusSq s c (h n).chart.base.coords))
          s t (forceSlope (placed g.chart) s g.chart.base.coords) (forceSlope (inverseCoord g.chart) t g.point) ρ) := by
  obtain ⟨S,first,section_,represented,bound,c,ρ,center,pr,extract⟩ :=
    based_screw_velocity_limit pos inj g s t ss ts m axis push hr base
  refine ⟨S,c,ρ,first,section_,represented,bound,center,pr,?_⟩
  intro u h member far
  let δ := fun n=>Real.sqrt (orbitRadiusSq s c (h n).chart.base.coords)
  obtain ⟨escape,_,sq,positive⟩ := CylinderModes.escaping_source_radii pos s t ss ts axis center m u h
    (fun n=>(member n).1) (fun n=>(member n).2.1) far
  obtain ⟨N,hn⟩ := eventually_atTop.mp positive
  let j := fun n : ℕ => n+N
  have inc : StrictMono j := fun _ _ lt=>Nat.add_lt_add_right lt _
  obtain ⟨lim⟩ := extract (u ∘ j) (h ∘ j) (δ ∘ j) (fun n=>member (j n))
    (fun n=>hn (n+N) (Nat.le_add_left ..)) (escape.comp inc.tendsto_atTop) (fun n=>(sq (j n)).symm)
  exact screw_velocity_limit_of_subsequence inc lim

end
end Ericksen.Plane.ScrewExterior
