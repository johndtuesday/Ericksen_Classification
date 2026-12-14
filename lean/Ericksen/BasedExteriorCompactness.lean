import Ericksen.PhysicalExteriorCompactness
import Ericksen.SecondDirectionCylinder
import Ericksen.FixedSpectrumBracketIsolation

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility AmbientGerm

/-- Starting from one matched physical germ, construct its based inverse
section, its uniform bracket bound, and its common-ball compactness with
both slope-preserving pure rotations for arbitrary escaping representatives.
A positive simple spectrum supplies bracket isolation internally. -/
theorem based_exterior_compactness {d r} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) :
    ∃ S : C(Domain r,AmbientGerm (meridianMark m (r:=r))),
      S (meridianBase m base)=sheet (inverseCoord g.chart) (meridianBase m base) ∧
      (∀ x,(S x).base=x) ∧ (∀ x,PhysicallyRepresented g s t m (S x)) ∧
      ExteriorTailBound g s t m S ∧
    ∃ (c : V) (ρ : ℝ),s.rotation (s.field c)=0 ∧ 0<ρ ∧
      ∀ (u : ℕ → Domain r) (h : ℕ → BasedFrame d) (δ : ℕ → ℝ),
      (∀ n,ExteriorWitness g s t m S (u n) (h n)) → (∀ n,0<δ n) → Tendsto δ atTop atTop →
      (∀ n,orbitRadiusSq s c (h n).chart.base.coords=(δ n)^2) →
      ∃ (φ : ℕ → ℕ) (T : V → RulerData) (f : BasedFrame d) (a b : Generator 0),
        StrictMono φ ∧ RulerJetLimit d ρ (fun n=>radiusRulers (h (φ n)) (δ (φ n))) T ∧
        f.point=0 ∧ f.chart.base.coords=0 ∧ f.state=(T 0).1 ∧ inverseCoord f.chart=inverseProjection ∘ T ∧
        f.axes=stateAxes d ∘ T ∧ AnalyticOnNhd ℝ (placed f.chart) f.chart.source ∧
        a.rotation=s.rotation ∧ b.rotation=t.rotation ∧ a.spin≠0 ∧ b.spin≠0 ∧
        dot a.spin a.translation=0 ∧ dot b.spin b.translation=0 ∧ a.field 0≠0 ∧ b.field 0≠0 ∧
        forwardMatch f a b ∧
        forceSlope (placed f.chart) a f.chart.base.coords=forceSlope (placed g.chart) s g.chart.base.coords ∧
        forceSlope (inverseCoord f.chart) b f.point=forceSlope (inverseCoord g.chart) t g.point := by
  have spec : Spectrum d:=⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  have iso:=fixed_spectrum_isolated_brackets d spec
  obtain ⟨S,first,sec_,phys,_⟩:=physical_inverse_section iso pos inj g s t ts axis push m hr base
  have bound:=physical_exterior_tail_bound iso pos inj g s t ss ts axis m hr S sec_ phys
  exact ⟨S,first,sec_,phys,bound,exterior_limit_of_tail_bound iso pos inj g s t ss ts m S bound⟩

end
end Ericksen.Plane.ScrewExterior
