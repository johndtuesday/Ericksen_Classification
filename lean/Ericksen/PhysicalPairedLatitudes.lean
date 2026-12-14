import Ericksen.ReciprocalAngularReading
import Ericksen.InverseAngularNormPressure
import Ericksen.MarkedLatitudeVolume

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Meridian

/-- The physical inverse pressure, on the Cartesian target neighborhood of the
same normalized chart, gives the reverse scalar pressure equation for any C²
reciprocal reading on the marked latitude germ. -/
theorem physical_reciprocal_angular_pressure {d : V} {N y M : ℝ→ℝ} {k u : ℝ}
    (a : AngularPhysicalChart d N y k u) (hu : u∈Ioo (-1:ℝ) 1) (hy : y u∈Ioo (-1:ℝ) 1)
    (pos : 0<N u) (cn : ContinuousAt N u) (cy : ContinuousAt y u) (reg : ContDiffAt ℝ 2 M (y u))
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 u] fun t=>(N t)⁻¹) :
    ∃ B : ℝ,angularNormOperator M =ᶠ[𝓝 (y u)] fun _=>B := by
  obtain ⟨B,h⟩:=inverse_angular_norm_poisson a.frame k a.drift a.dilation
  have field:=physical_reciprocal_norm_field a hu hy pos cn cy recip
  have lap:=(cartesian_laplacian_germ field).symm.trans h
  let q:=angularTransfer N y a.longitude (angularSection u)
  have base : a.frame.point=angularSphere q:=by
    change placed a.frame.chart a.frame.chart.base.coords=_
    rw [a.mark];exact a.agreement.self_of_nhds
  rw [base] at lap
  exact ⟨B,angular_pressure_at_target (q:=q) (mul_pos one_pos (Real.sqrt_pos.mpr pos)) hy reg lap⟩

/-- Both scalar pressure equations and the signed volume derivative follow
from one physical section and the equilibrium of its frame. The analytic
reciprocal norm at the actual target latitude is constructed by the proof. -/
theorem marked_paired_pressure_system {d : V} {N y : ℝ→ℝ} {k u : ℝ}
    (a : PhysicalAngularMark d N y k u) (hu : u∈Ioo (-1:ℝ) 1) (k0 : k≠0) :
    ∃ (M : ℝ→ℝ) (A B : ℝ),0<N u ∧ y u∈Ioo (-1:ℝ) 1 ∧ ContDiffAt ℝ 2 N u ∧
      AnalyticAt ℝ M (y u) ∧ (∀ᶠ t in 𝓝 u,HasDerivAt y (k⁻¹/(Real.sqrt (N t))^3) t) ∧
      ((fun t=>M (y t)) =ᶠ[𝓝 u] fun t=>(N t)⁻¹) ∧
      (angularNormOperator N =ᶠ[𝓝 u] fun _=>A) ∧ (angularNormOperator M =ᶠ[𝓝 (y u)] fun _=>B) := by
  obtain ⟨sn,sy,pos,hy,⟨chart⟩⟩:=physical_mark_produces_chart a hu
  obtain ⟨A,eq⟩:=(physical_angular_equations chart hu hy pos sn (sy.differentiableAt (by norm_num))).1
  have vol:=marked_latitude_volume a hu
  obtain ⟨M,am,recip⟩:=analytic_reciprocal_reading hu (inv_ne_zero k0) pos sn eq vol
  obtain ⟨B,rev⟩:=physical_reciprocal_angular_pressure chart hu hy pos sn.continuousAt sy.continuousAt am.contDiffAt recip
  exact ⟨M,A,B,pos,hy,sn,am,vol,recip,eq,rev⟩

/-- Lemma I.1 on an actual normalized common rotation and homothety section.
For every nonzero signed rotation rate and arbitrary target drift the specified
norm and latitude have one of the two forms on a neighborhood of the original
reading. No scalar pressure equation or continuation data are premises. -/
theorem physical_paired_norm_classification {d : V} {N y : ℝ→ℝ} {k u : ℝ}
    (a : PhysicalAngularMark d N y k u) (hu : u∈Ioo (-1:ℝ) 1) (k0 : k≠0) :
    (∃ μ c : ℝ,0<μ ∧ (N =ᶠ[𝓝 u] fun _=>μ) ∧ y =ᶠ[𝓝 u] fun t=>k⁻¹/(Real.sqrt μ)^3*t+c) ∨
      ∃ μ b : ℝ,b*μ≠0 ∧ (N =ᶠ[𝓝 u] fun t=>μ+b*t^2) ∧ y =ᶠ[𝓝 u] fun t=>k⁻¹*t/(μ*Real.sqrt (N t)) := by
  obtain ⟨M,A,B,pos,hy,sn,am,vol,recip,eq,rev⟩:=marked_paired_pressure_system a hu k0
  exact paired_norm_classification hu hy (inv_ne_zero k0) pos sn am.contDiffAt vol recip eq rev

end
end Ericksen.Variable
