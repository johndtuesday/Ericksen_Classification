import Ericksen.PhysicalPairedLatitudes
import Ericksen.IsochoricInverseChart
import Ericksen.BracketDevelopment

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix Meridian

/-- At a fixed simple spectrum, the two original Cauchy pressure balances and
the unit Jacobian produce the actual smooth marked principal frame. Only
pointwise orthogonal diagonalizability on a neighborhood is assumed. -/
theorem two_force_principal_frame (c : Chart) (iso : isochoric c) {d : V} (distinct : Function.Injective d)
    (spec : ∀ᶠ z in 𝓝 (c.place c.base).coords,∃ Q : Mat,Q.transpose*Q=1 ∧
      spatialB c z=BlockStress.conjugate Q (Matrix.diagonal d)) {p q : V→ℝ}
    (hp : pressureBalances (spatialB c) p (c.place c.base).coords)
    (hq : pressureBalances (fun z=>(spatialB c z).adjugate) q (c.place c.base).coords) :
    ∃ f : BasedFrame d,f.chart=c := by
  have pair : ∀ᶠ z in 𝓝 (c.place c.base).coords,tracePair (spatialB c z)=tracePair (Matrix.diagonal d):=by
    filter_upwards [spec] with z ⟨Q,o,eq⟩
    rw [eq];exact BlockStress.pair_conj _ _ o
  exact basedFrame_of_chart c (incompressible_of_fixed_pair_pressures c iso pair hp hq) d distinct spec

/-- The two-force version of Lemma I.1 on the original normalized sector in
the simple-spectrum branch. Both scalar readings are measured on the actual
unit section. No universal-energy predicate, smooth eigenframe, pressure
ODE, scalar continuation, or zero target drift is supplied. -/
theorem paired_section_of_two_forces (c : Chart) (iso : isochoric c) {d : V} (distinct : Function.Injective d)
    (spec : ∀ᶠ z in 𝓝 (c.place c.base).coords,∃ Q : Mat,Q.transpose*Q=1 ∧
      spatialB c z=BlockStress.conjugate Q (Matrix.diagonal d)) {p q : V→ℝ}
    (hp : pressureBalances (spatialB c) p (c.place c.base).coords)
    (hq : pressureBalances (fun z=>(spatialB c z).adjugate) q (c.place c.base).coords)
    {N y : ℝ→ℝ} {u k η : ℝ} {v : V} (hu : u∈Ioo (-1:ℝ) 1) (k0 : k≠0)
    (mark : c.base.coords=angularSphere (angularSection u)) (hr : 0<v 0) (ht : v 2∈Ioo (-1:ℝ) 1)
    (tar : placed c c.base.coords=angularSphere v)
    (rot : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z ((axisRotation 1).field z)=(axisRotation k).field (placed c z))
    (dil : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z z=placed c z+η • (axisRotation k).field (placed c z))
    (readings : ∀ᶠ t in 𝓝 u,let z:=placed c (angularSphere (angularSection t));N t=normRadius z^2 ∧ y t=axialCosine z) :
    (∃ μ b : ℝ,0<μ ∧ (N =ᶠ[𝓝 u] fun _=>μ) ∧ y =ᶠ[𝓝 u] fun t=>k⁻¹/(Real.sqrt μ)^3*t+b) ∨
      ∃ μ b : ℝ,b*μ≠0 ∧ (N =ᶠ[𝓝 u] fun t=>μ+b*t^2) ∧ y =ᶠ[𝓝 u] fun t=>k⁻¹*t/(μ*Real.sqrt (N t)) := by
  obtain ⟨f,rfl⟩:=two_force_principal_frame c iso distinct spec hp hq
  exact physical_paired_norm_classification (d:=d) ⟨f,η,v,mark,hr,ht,mark ▸ tar,rot,dil,readings⟩ hu k0

end
end Ericksen.Variable
