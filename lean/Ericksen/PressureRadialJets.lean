import Ericksen.InwardMeasuredPressureJets
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- Ordinary coefficients through order two at radius zero. The last coefficient
is half the second derivative. Analyticity controls derivatives on a neighborhood. -/
structure PressureRadialJet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  value : f 0=a
  first : deriv f 0=b
  second : deriv (deriv f) 0=2*c

/-- The Taylor jet of any scalar analytic germ, with the ordinary quadratic coefficient. -/
theorem pressure_radial_jet {f : ℝ → ℝ} (af : AnalyticAt ℝ f 0) :
    PressureRadialJet f (f 0) (deriv f 0) (deriv (deriv f) 0/2) :=
  ⟨af,rfl,rfl,by ring⟩

/-- A constant germ contributes only its constant coefficient. -/
theorem pressure_jet_const (a : ℝ) : PressureRadialJet (fun _ => a) a 0 0 := by
  constructor <;> simp [analyticAt_const]

/-- The radius coordinate has a unit linear coefficient and no quadratic term. -/
theorem pressure_jet_radius : PressureRadialJet (fun r : ℝ => r) 0 1 0 := by
  exact ⟨analyticAt_id,rfl,by simp,by simp⟩

/-- A one-sided identity between scalar analytic radial germs identifies all
three coefficients, including when the original equations hold only for positive radius. -/
theorem pressure_jet_unique {f g : ℝ → ℝ} {a b c d e h : ℝ}
    (u : PressureRadialJet f a b c) (v : PressureRadialJet g d e h)
    (eq : f =ᶠ[𝓝[>] (0:ℝ)] g) : a=d ∧ b=e ∧ c=h := by
  have same : f =ᶠ[𝓝 (0:ℝ)] g := by
    rcases u.analytic.eventually_eq_or_eventually_ne v.analytic with s|s
    · exact s
    · have restricted := s.filter_mono (nhdsWithin_mono 0 (show Ioi (0:ℝ)⊆{0}ᶜ from fun _ h => h.ne'))
      obtain ⟨_,h,k⟩ := (eq.and restricted).exists
      exact False.elim (k h)
  exact ⟨u.value.symm.trans (same.self_of_nhds.trans v.value),u.first.symm.trans (same.deriv_eq.trans v.first),
    by linarith only [u.second,v.second,same.deriv.deriv_eq]⟩

/-- Addition adds each coefficient. -/
theorem pressure_jet_add {f g : ℝ → ℝ} {a b c A B C : ℝ}
    (u : PressureRadialJet f a b c) (v : PressureRadialJet g A B C) :
    PressureRadialJet (fun t => f t+g t) (a+A) (b+B) (c+C) := by
  have df : deriv (fun t => f t+g t) =ᶠ[𝓝 0] fun t => deriv f t+deriv g t := by
    filter_upwards [u.analytic.eventually_analyticAt,v.analytic.eventually_analyticAt] with t h k
    exact deriv_add h.differentiableAt k.differentiableAt
  refine ⟨u.analytic.add v.analytic,by simp [u.value,v.value],by simpa [u.first,v.first] using df.self_of_nhds,?_⟩
  rw [df.deriv_eq,deriv_add u.analytic.deriv.differentiableAt v.analytic.deriv.differentiableAt,u.second,v.second]; ring

/-- Subtraction subtracts each coefficient. -/
theorem pressure_jet_sub {f g : ℝ → ℝ} {a b c A B C : ℝ}
    (u : PressureRadialJet f a b c) (v : PressureRadialJet g A B C) :
    PressureRadialJet (fun t => f t-g t) (a-A) (b-B) (c-C) := by
  have df : deriv (fun t => f t-g t) =ᶠ[𝓝 0] fun t => deriv f t-deriv g t := by
    filter_upwards [u.analytic.eventually_analyticAt,v.analytic.eventually_analyticAt] with t h k
    exact deriv_sub h.differentiableAt k.differentiableAt
  refine ⟨u.analytic.sub v.analytic,by simp [u.value,v.value],by simpa [u.first,v.first] using df.self_of_nhds,?_⟩
  rw [df.deriv_eq,deriv_sub u.analytic.deriv.differentiableAt v.analytic.deriv.differentiableAt,u.second,v.second]; ring

/-- The quadratic coefficient of a product includes the product of the linear coefficients. -/
theorem pressure_jet_mul {f g : ℝ → ℝ} {a b c A B C : ℝ}
    (u : PressureRadialJet f a b c) (v : PressureRadialJet g A B C) :
    PressureRadialJet (fun t => f t*g t) (a*A) (b*A+a*B) (c*A+b*B+a*C) := by
  have df : deriv (fun t => f t*g t) =ᶠ[𝓝 0] fun t => deriv f t*g t+f t*deriv g t := by
    filter_upwards [u.analytic.eventually_analyticAt,v.analytic.eventually_analyticAt] with t h k
    exact deriv_mul h.differentiableAt k.differentiableAt
  have f₁ := u.analytic.differentiableAt.hasDerivAt
  have f₂ := u.analytic.deriv.differentiableAt.hasDerivAt
  have g₁ := v.analytic.differentiableAt.hasDerivAt
  have g₂ := v.analytic.deriv.differentiableAt.hasDerivAt
  refine ⟨u.analytic.mul v.analytic,by simp [u.value,v.value],by simpa only [u.value,v.value,u.first,v.first] using df.self_of_nhds,?_⟩
  rw [df.deriv_eq,((f₂.mul g₁).add (f₁.mul g₂)).deriv,u.first,v.first,u.second,v.second,u.value,v.value]; ring

/-- The normalized radial derivative multiplies the linear and quadratic coefficients by one and two. -/
theorem pressure_jet_euler {f : ℝ → ℝ} {a b c : ℝ} (u : PressureRadialJet f a b c) :
    PressureRadialJet (fun t => t*deriv f t) 0 b (2*c) := by
  have h := pressure_jet_mul pressure_jet_radius (pressure_radial_jet u.analytic.deriv)
  simpa only [zero_mul,one_mul,zero_add,add_zero,u.first,u.second] using h

/-- Transport a prescribed jet along an equality on the positive half-germ. -/
theorem pressure_jet_transfer {f g : ℝ → ℝ} {a b c : ℝ} (j : PressureRadialJet f a b c)
    (ag : AnalyticAt ℝ g 0) (eq : f =ᶠ[𝓝[>] (0:ℝ)] g) : PressureRadialJet g a b c := by
  have k := pressure_radial_jet ag
  obtain ⟨rfl,rfl,rfl⟩ := pressure_jet_unique j k eq
  exact k

/-- A product of radius squared and an analytic germ reads the value of that germ. -/
theorem pressure_jet_quadratic {f : ℝ → ℝ} (a : AnalyticAt ℝ f 0) :
    PressureRadialJet (fun r => (r*r)*f r) 0 0 (f 0) := by
  simpa only [zero_mul,mul_zero,one_mul,add_zero,zero_add] using
    pressure_jet_mul (pressure_jet_mul pressure_jet_radius pressure_jet_radius) (pressure_radial_jet a)

end
end Ericksen.Plane.CylinderModes
