import Ericksen.PairedPoleRegularity
import Ericksen.PairedInversePolynomial

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- An analytic inverse profile defined on a connected open scalar set
from the marked latitude through either pole is an even quadratic on
that entire set. The pressure equation is needed only as a germ at the
original latitude. The endpoint is a scalar parameter. -/
theorem inverse_profile_through_pole {M : ℝ→ℝ} {U : Set ℝ} {v e B : ℝ}
    (op : IsOpen U) (conn : IsPreconnected U) (hv : v∈U) (he : e∈U) (pole : e^2=1)
    (an : AnalyticOnNhd ℝ M U) (eq : angularNormOperator M =ᶠ[𝓝 v] fun _=>B) :
    ∃ α δ : ℝ,EqOn M (fun t=>α+δ*t^2) U := by
  have ao : AnalyticOnNhd ℝ (angularNormOperator M) U := fun t ht=>
    (analyticAt_const.mul (an t ht)).add (((analyticAt_const.sub (analyticAt_id.pow 2)).mul (an t ht).deriv).deriv)
  have every:=ao.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) conn hv eq
  obtain ⟨α,δ,pol⟩:=regular_pole_quadratic pole (an e he).contDiffAt
    (Filter.mem_of_superset (op.mem_nhds he) every)
  exact ⟨α,δ,an.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _=>analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))) conn he pol⟩

/-- The two stated alternatives of I.1 from either an even quadratic
forward norm germ or a continuation of its inverse norm to a scalar
pole. This keeps the remaining continuation input separate from all
signed-volume and pressure arguments. -/
theorem paired_norm_alternatives {N M y : ℝ→ℝ} {x κ A B : ℝ} (k : κ≠0)
    (pos : 0<N x) (sm : ContDiffAt ℝ 2 N x) (im : ContDiffAt ℝ 2 M (y x))
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(N t)⁻¹)
    (fEq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A)
    (iEq : angularNormOperator M =ᶠ[𝓝 (y x)] fun _=>B)
    (continued : (∃ μ b : ℝ,N =ᶠ[𝓝 x] fun t=>μ+b*t^2) ∨
      ∃ (H : ℝ→ℝ) (U : Set ℝ) (e : ℝ), IsOpen U ∧ IsPreconnected U ∧ y x∈U ∧ e∈U ∧
        e^2=1 ∧ AnalyticOnNhd ℝ H U ∧ H =ᶠ[𝓝 (y x)] M) :
    (∃ μ c : ℝ,0<μ ∧ (N =ᶠ[𝓝 x] fun _=>μ) ∧ y =ᶠ[𝓝 x] fun t=>κ/(Real.sqrt μ)^3*t+c) ∨
      ∃ μ b : ℝ,b*μ≠0 ∧ (N =ᶠ[𝓝 x] fun t=>μ+b*t^2) ∧
        y =ᶠ[𝓝 x] fun t=>κ*t/(μ*Real.sqrt (N t)) := by
  have quadratic : ∃ μ b : ℝ,N =ᶠ[𝓝 x] fun t=>μ+b*t^2 := by
    rcases continued with found|⟨H,U,e,op,conn,hy,he,pole,an,germ⟩
    · exact found
    have hi : angularNormOperator H =ᶠ[𝓝 (y x)] fun _=>B := by
      filter_upwards [iEq,germ.eventually_nhds] with t eq g
      have d : deriv H =ᶠ[𝓝 t] deriv M := g.eventually_nhds.mono fun z h=>(show H =ᶠ[𝓝 z] M from h).deriv_eq
      have flux : (fun u=>(1-u^2)*deriv H u) =ᶠ[𝓝 t] fun u=>(1-u^2)*deriv M u :=
        d.mono fun z h=>congrArg (fun a=> (1-z^2)*a) h
      simpa only [angularNormOperator,g.self_of_nhds,flux.deriv_eq] using (show angularNormOperator M t=B from eq)
    obtain ⟨α,δ,l⟩:=inverse_profile_through_pole op conn hy he pole an hi
    have localPoly : M =ᶠ[𝓝 (y x)] fun t=>α+δ*t^2 :=
      germ.symm.trans (Filter.mem_of_superset (op.mem_nhds hy) l)
    exact (forward_of_inverse_quadratic k pos sm vol
      (recip.symm.trans (vol.self_of_nhds.continuousAt.tendsto.eventually localPoly)) fEq).2
  obtain ⟨μ,b,form⟩:=quadratic
  have volume := vol.and form
  by_cases zero : b=0
  · subst b
    have flat : N =ᶠ[𝓝 x] fun _=>μ := by simpa using form
    obtain ⟨c,h⟩:=paired_constant_latitude ((vol.and flat).mono fun t h=>h.2 ▸ h.1)
    exact Or.inl ⟨μ,c,(show N x=μ from flat.self_of_nhds) ▸ pos,flat,h⟩
  · have vi : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (μ+b*t^2))^3) t :=
      volume.mono fun t h=>(show N t=μ+b*t^2 from h.2) ▸ h.1
    have fi := recip.trans (form.mono fun _ e=>congrArg Inv.inv e)
    obtain ⟨nm,l⟩:=paired_quadratic_latitude k zero ((show N x=μ+b*x^2 from form.self_of_nhds) ▸ pos) im vi fi iEq
    exact Or.inr ⟨μ,b,mul_ne_zero zero nm,form,(l.and form).mono fun t h=>by change y t=κ*t/(μ*Real.sqrt (N t));rw [h.2];exact h.1⟩

end
end Ericksen.Variable
