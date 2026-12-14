import Ericksen.LocalRotationPressureAlternative

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

open Ericksen.Plane.CylinderModes Ericksen.Plane.RadialLift Ericksen.Plane.Meridian
open Ericksen.OrbitPair

/-- The two whole-half-plane mobilities, with both sources measured on the
original physical mark. The lower bound, upper bound, and gradient constant
are global. The quadratic-form comparison uses the supplied spectral interval. -/
def rotationHalfPlaneData {d : V} (m : RotationMark d) (b : RotationPoses m)
    (R Z ψ : P→ℝ) (l h : ℝ) : Prop :=
  let a:=fun y : P=>b.v^2*(R y)^2/(y 0)^2
  let A:=scalarQuotientMobility a
  let B:=inverseRotationMobility R Z b.v
  ∃ lo H C : ℝ,0<lo ∧ 0≤C ∧ halfPlaneGradientBound ψ C ∧
    ∀ y : P,0<y 0 → lo≤a y ∧ a y≤H ∧
      weightedFluxDivergence A ψ y=forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords*y 0 ∧
      weightedFluxDivergence B ψ y= -forceSlope (inverseCoord m.frame.chart) m.target m.frame.point*y 0 ∧
      ∀ x,l*quotientForm A y x≤quotientForm B y x ∧ quotientForm B y x≤h*quotientForm A y x

/-- A single off-axis physical pure-rotation mark constructs one global analytic
quotient satisfying both physical source equations, its spectral comparison,
and the C/r bound with the same phase on the entire positive half-plane. -/
theorem marked_rotation_half_plane {d : V} (m : RotationMark d) {l h : ℝ}
    (hl : 0<l) (interval : ∀ i,d i∈Icc l h) :
    ∃ (b : RotationPoses m) (R Z ψ : P→ℝ),AnalyticOnNhd ℝ R {y | 0<y 0} ∧
      AnalyticOnNhd ℝ Z {y | 0<y 0} ∧ AnalyticOnNhd ℝ ψ {y | 0<y 0} ∧
      (∀ y : P,0<y 0 → 0<R y) ∧
      (placed b.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding ![b.radius,0])]
        quotientPlacement R Z ψ (b.v/b.w) b.v) ∧ rotationHalfPlaneData m b R Z ψ l h := by
  obtain ⟨b,inverse⟩:=rotation_poses_both_pressures m
  obtain ⟨R,Z,ψ,sR,sZ,sψ,pos,germ⟩:=physical_rotation_quotient b.frame m.positive m.simple b.sourceRate
    b.targetRate.ne' b.off b.base b.matched
  let o:=meridianEmbedding (![b.radius,0]:P)
  have mark : F3.source o=b.frame.chart.base.coords:=(source_meridian_section _).trans b.base.symm
  have atMark : 0<R (radiusHeight o):=by rw [show radiusHeight o=(![b.radius,0]:P) from radius_height_meridian _];exact pos _ b.off
  obtain ⟨_,lo,H,C,plo,pC,rng,grad,plus⟩:=based_rotation_forward_data b.frame b.off mark b.sourceRate.ne'
    b.targetRate.ne' atMark sR sZ sψ germ
  have minus:=inverse_rotation_equation b.frame.inc b.off mark b.sourceRate.ne' sR sZ sψ germ
  have bounds:=rotation_mobility_bounds b.frame hl interval b.off mark b.sourceRate.ne' b.targetRate.ne' atMark sR sZ sψ germ
  refine ⟨b,R,Z,ψ,sR,sZ,sψ,pos,germ,lo,H,C,plo,pC,grad,?_⟩
  intro y hy
  exact ⟨(rng y hy).1,(rng y hy).2,b.pressure ▸ plus y hy,inverse ▸ minus y hy,bounds y hy⟩

end
end Ericksen.Variable
