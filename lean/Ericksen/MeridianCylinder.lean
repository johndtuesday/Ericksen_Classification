import Ericksen.AxialZeroCylinder
import Ericksen.PhysicalMeridianAxis
import Ericksen.MeridianFlowInvariance
import Ericksen.MeridianCoefficientJet
import Ericksen.MeridianScaleJet

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian

/-- Ambient time-space germs along K. Invariance of K is derived separately
from the motions on the physical image. -/
structure MeridianAmbientFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (V : E → E) where
  flow : ℝ × E → E
  smooth : ∀ t x, x ∈ K → ContDiffAt ℝ 2 flow (t,x)
  zero : ∀ x ∈ K, (fun y => flow (0,y)) =ᶠ[𝓝 x] id
  inverse : ∀ t x, x ∈ K → (fun y => flow (-t,flow (t,y))) =ᶠ[𝓝 x] id
  ode : ∀ t x, x ∈ K → ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => flow (s,y)) (V (flow (t,y))) t

/-- Recover the invariant-set part of a complete flow from the source
half-plane dynamics and the ambient ODE germs along the closure. -/
def completeGermsFromMeridian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ξ : OrbitPlane → E) (V : E → E) (i : Fin 2) (reg : ContDiff ℝ 1 V)
    (smooth : DifferentiableOn ℝ Ξ {y | 0 < y 0})
    (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField i y) = V (Ξ y))
    (P : MeridianAmbientFlow (closure (Ξ '' {y | 0 < y 0})) V) :
    CompleteFlowGerms (closure (Ξ '' {y | 0 < y 0})) V where
  flow := P.flow
  inside := normalized_flow_preserves_closure Ξ V i reg smooth push P.flow
    (fun _ h => (P.zero _ (subset_closure h)).self_of_nhds)
    (fun _ h t => (P.ode t _ (subset_closure h)).self_of_nhds)
    (fun t x hx => ((P.smooth t x hx).continuousAt.comp
      (continuousAt_const.prodMk (continuousAt_id (x := x)))).continuousWithinAt)
  smooth := P.smooth
  zero := P.zero
  inverse := P.inverse
  ode := P.ode

theorem real_augmented_image_closure (K : Set (Vec 17 × V)) :
    realAugmentedPoint '' closure K = closure (realAugmentedPoint '' K) := by
  let e := (Homeomorph.sumPiEquivProdPi (Fin 17) (Fin 3) (fun _ => ℝ)).symm
  have eq : (e : (Vec 17 × V) → AugmentedIndex → ℝ) = realAugmentedPoint := by
    funext z i; cases i <;> rfl
  rw [←eq,e.image_closure]

/-- Physical cylinder theorem for the explicit normalized polynomial
fields. Their bracket, invariance and independent axial state reading
are derived. The two differential pushforwards and the ambient ODE germs
are required as inputs. -/
theorem cylinder_from_meridian_pushforwards (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (kernel : ∀ y : P,0<y 0 → let z:=rotationReading (fun q=>(g q).state) u y
      motionColumns d z.1 (Fin.snoc z.2 0)=0)
    (bound : DimensionBound d) (iso : IsolatedBrackets d) (circle : CircleGeometry)
    (circles : ∀ y : P, 0 < y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v = ‖brackets (dilation (y 0) (g y).state)‖)
    :
    let ω := Real.sqrt (dot s.spin s.spin)
    let R := polynomialVelocity (normalizedRadialPoly d (dot s.spin s.spin))
    let Z := polynomialVelocity (normalizedAxialPoly d ω)
    let Ξ := realAugmentedPoint ∘ rotationReading (fun y => (g y).state) u
    let K := closure (Ξ '' {y | 0 < y 0})
    ContDiffOn ℝ 2 Ξ {y | 0 < y 0} →
    (∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField 0 y) = R (Ξ y)) →
    (∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField 1 y) = Z (Ξ y)) →
    MeridianAmbientFlow K R → MeridianAmbientFlow K Z →
    ∃ z ∈ closure (rotationReading (fun y => (g y).state) u '' {y | 0 < y 0}),
      realizedAngularCylinder d s t k l z := by
  intro ω R Z Ξ K sm rad ax P Q
  have cr : ContDiff ℝ 1 R := contDiff_pi.mpr fun i => state_polynomial_smooth _
  have cz : ContDiff ℝ 1 Z := contDiff_pi.mpr fun i => state_polynomial_smooth _
  have eq : realAugmentedPoint '' closure (rotationReading (fun y => (g y).state) u '' {y | 0 < y 0}) = K := by
    rw [real_augmented_image_closure,image_image]; rfl
  have physical := cylinder_from_affine_flow_readings d g u s t k l pos inj ns nt ps pt slope input kernel
    bound iso circle circles R Z cr cz
  dsimp only at physical
  rw [eq] at physical
  apply physical (completeGermsFromMeridian Ξ R 0 cr (sm.differentiableOn (by norm_num)) rad P)
    (completeGermsFromMeridian Ξ Z 1 cz (sm.differentiableOn (by norm_num)) ax Q)
    (normalized_pushforward_bracket Ξ R Z sm cr cz rad ax)
  intro z hz
  obtain ⟨orth,unit⟩ := closure_axial_unit_orthogonal d g u s t k l pos inj ns nt ps pt input hz
  exact ⟨_,orthogonal_unit_outside_span _ _ orth unit,physical_axial_state_columns d ω z.1 z.2⟩

end
end Ericksen.Plane
