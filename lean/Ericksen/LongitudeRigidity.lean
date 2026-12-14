import Ericksen.CalibratedLongitude

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Matrix

/-- A vanishing derivative on a germ gives constant agreement on a
smaller real open germ. -/
theorem stationary_longitude_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (df : ∀ᶠ y in 𝓝 x,HasFDerivAt f (0 : E →L[ℝ] ℝ) y) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp df
  have mem := Metric.mem_ball_self (x:=x) hr
  filter_upwards [Metric.isOpen_ball.mem_nhds mem] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜:=ℝ) (convex_ball x r).isPreconnected
    (fun z hz => (sub hz).differentiableAt.differentiableWithinAt) (fun {z} hz => (sub hz).fderiv) hy mem

/-- Integrating the local slope equation gives the elementary two-term
expression in inclination. The integration uses only the marked germ. -/
theorem longitude_inclination_solution (v : ℝ → ℝ) (B t₀ : ℝ)
    (ode : ∀ᶠ t in 𝓝 t₀,HasDerivAt v ((B+t*v t)/(1+t^2)) t) :
    ∃ A : ℝ,∀ᶠ t in 𝓝 t₀,v t=A*Real.sqrt (1+t^2)+B*t := by
  let W := fun t => (v t-B*t)/Real.sqrt (1+t^2)
  have zero : ∀ᶠ t in 𝓝 t₀,HasDerivAt W 0 t := by
    filter_upwards [ode] with t dv
    have pos : 0<1+t^2 := by positivity
    have root := Real.sqrt_pos.mpr pos
    have ds := ((Real.hasDerivAt_sqrt pos.ne').comp t (((hasDerivAt_id' t).pow 2).const_add 1))
    have d := (dv.sub ((hasDerivAt_id' t).const_mul B)).div ds root.ne'
    convert d using 1
    simp only [Function.comp_apply,id_eq,one_mul,mul_one,pow_one]
    field_simp [pos.ne',root.ne']
    linear_combination (norm:=ring_nf) (-2*(B+t*v t-(1+t^2)*B))*Real.sq_sqrt pos.le
  have ct := stationary_longitude_germ (f:=W) (zero.mono fun t h => h.hasFDerivAt.congr_fderiv (by ext; simp))
  refine ⟨W t₀,?_⟩
  filter_upwards [ct] with t h
  change (v t-B*t)/Real.sqrt (1+t^2)=_ at h
  have e := (div_eq_iff (by positivity : Real.sqrt (1+t^2)≠0)).mp h
  linarith only [e]

private def energyPolynomial (c K X Y s : ℝ) :=
  (4*c*s^2-(s^2-1)*(X*s^2+Y))^2+4*s^2*(X*s^2+Y)^2-16*K*s^4

private theorem polynomial_constant_term {c K X Y s₀ : ℝ}
    (germ : energyPolynomial c K X Y =ᶠ[𝓝 s₀] fun _ => 0) :
    Y=0 ∧ ∀ s : ℝ,energyPolynomial c K X Y s=0 := by
  have an : AnalyticOnNhd ℝ (energyPolynomial c K X Y) univ := by
    intro s _
    unfold energyPolynomial
    fun_prop
  have all (s : ℝ) := an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=(0:ℝ)))
    isPreconnected_univ (mem_univ s₀) germ (mem_univ s)
  have at0 := all 0
  simp [energyPolynomial] at at0
  exact ⟨at0,all⟩

/-- A local constant-energy identity annihilates both coefficients
of the pressure ODE solution. Rational parametrization makes this an
identity of real polynomials, including its constant and leading terms. -/
theorem longitude_energy_eliminates_modes (A B c K t₀ : ℝ)
    (energy : ∀ᶠ t in 𝓝 t₀,let v := A*Real.sqrt (1+t^2)+B*t; (c-t*v)^2+v^2=K) : A=0 ∧ B=0 := by
  let s₀ := t₀+Real.sqrt (1+t₀^2)
  have root : |t₀|<Real.sqrt (1+t₀^2) := (Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
  have hs : 0<s₀ := by dsimp [s₀]; linarith only [neg_abs_le t₀,root]
  let t := fun s : ℝ => (s^2-1)/(2*s)
  have base : t s₀=t₀ := by
    apply (div_eq_iff (by positivity : 2*s₀≠0)).mpr
    dsimp [s₀]; nlinarith only [Real.sq_sqrt (by positivity : 0≤1+t₀^2)]
  have near : Tendsto t (𝓝 s₀) (𝓝 t₀) := base ▸ (show ContinuousAt t s₀ by dsimp [t]; fun_prop (disch:=positivity)).tendsto
  have poly : energyPolynomial c K (A+B) (A-B) =ᶠ[𝓝 s₀] fun _ => 0 := by
    filter_upwards [near.eventually energy,lt_mem_nhds hs] with s h pos
    have sr : Real.sqrt (1+(t s)^2)=(s^2+1)/(2*s) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      dsimp [t]; field_simp; ring
    dsimp only at h
    rw [sr] at h
    dsimp [t] at h
    suffices z : (2*s)^2 * energyPolynomial c K (A+B) (A-B) s=0 from (mul_eq_zero.mp z).resolve_left (by positivity)
    dsimp [energyPolynomial]
    field_simp [pos.ne'] at h
    linear_combination (norm:=ring_nf) h
  obtain ⟨zero,all⟩ := polynomial_constant_term poly
  have rev : energyPolynomial (-c) K (A-B) (A+B) =ᶠ[𝓝 (1:ℝ)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with s hs
    have inv := all s⁻¹
    suffices z : s^14*energyPolynomial (-c) K (A-B) (A+B) s=0 from (mul_eq_zero.mp z).resolve_left (by positivity)
    dsimp [energyPolynomial] at inv ⊢
    field_simp [hs.ne'] at inv
    linear_combination (norm:=ring_nf) inv
  have both := (polynomial_constant_term rev).1
  constructor <;> linarith only [zero,both]

/-- On a single real inclination interval the constant trace energy
and the pressure equation force the axial phase slope to vanish. -/
theorem longitude_inclination_rigidity {v : ℝ → ℝ} {B c K t₀ : ℝ}
    (ode : ∀ᶠ t in 𝓝 t₀,HasDerivAt v ((B+t*v t)/(1+t^2)) t)
    (energy : ∀ᶠ t in 𝓝 t₀,(c-t*v t)^2+(v t)^2=K) :
    B=0 ∧ v =ᶠ[𝓝 t₀] fun _ => 0 := by
  obtain ⟨A,localForm⟩ := longitude_inclination_solution v B t₀ ode
  have claim := longitude_energy_eliminates_modes A B c K t₀ (by
    filter_upwards [localForm,energy] with t h e; simpa only [←h] using e)
  exact ⟨claim.2,localForm.mono fun t h => by simpa only [claim.1,claim.2,zero_mul,add_zero] using h⟩

end
end Ericksen.Plane
