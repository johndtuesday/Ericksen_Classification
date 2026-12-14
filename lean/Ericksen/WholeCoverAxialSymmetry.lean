import Ericksen.VanishingShellBoundary

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- A C² homogeneous field with finite mass and O(sin θ) polar decay
has zero longitude derivative everywhere on the cover for every nonzero spin. -/
theorem shell_finite_mass_rigidity (v : ℝ → ℝ → ℝ) (ω C : ℝ) (nw : ω≠0)
    (reg : ∀ z∈shellStrip,ContDiffAt ℝ 2 (Function.uncurry v) z)
    (law : ∀ z∈shellStrip,shellOperator ω v z.1 z.2=0)
    (pole : ∀ z∈shellStrip,|v z.1 z.2|≤C*Real.sin z.1)
    (mass : IntegrableOn (fun z : ℝ × ℝ=>Real.sin z.1*v z.1 z.2^2) shellStrip) :
    ∀ z∈shellStrip,shellP v z.1 z.2=0 := by
  have energy:=shell_global_gradient v ω C reg law pole mass
  have zero:=shell_zero_drift_integral v ω reg law mass energy
  have integ:= (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) nw)
  have op : IsOpen shellStrip:=isOpen_Ioo.prod isOpen_univ
  have bound z (hz : z∈shellStrip):=shell_energy_flux_bounds v ω z hz ((reg z hz).differentiableAt (by decide))
  have sm : ContinuousOn (shellSquare v) shellStrip:=by
    have cp : ContinuousOn (Function.uncurry (shellP v)) shellStrip:=fun z hz=>
      (shell_partial_regular v 1 z (reg z hz)).2.continuousAt.continuousWithinAt
    exact (Real.continuous_sin.comp continuous_fst).continuousOn.mul (cp.pow 2)
  have mem:=ae_restrict_mem (μ:=volume) op.measurableSet
  have pos : ∀ᵐ z ∂volume.restrict shellStrip,0≤shellSquare v z:=mem.mono fun z hz=>(bound z hz).1
  have finite : IntegrableOn (shellSquare v) shellStrip:=energy.mono' (sm.aestronglyMeasurable op.measurableSet)
    (mem.mono fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (bound z hz).1];exact (bound z hz).2.1)
  have ae:=(integral_eq_zero_iff_of_nonneg_ae pos finite).mp integ
  have pt:=Measure.eqOn_open_of_ae_eq ae op sm continuousOn_const
  intro z hz
  have eq : Real.sin z.1*(shellP v z.1 z.2)^2=0:=pt hz
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne')

/-- A bounded differentiable function on the entire real line with
zero second derivative has zero first derivative and is constant.
No longitude periodicity is imposed. -/
theorem bounded_affine_longitude (u : ℝ → ℝ) (C : ℝ) (du : Differentiable ℝ u)
    (ddu : Differentiable ℝ (deriv u)) (eq : ∀ t,deriv (deriv u) t=0) (bound : ∀ t,|u t|≤C) :
    ∀ t,deriv u t=0 ∧ u t=u 0 := by
  let k:=deriv u 0
  have fixed (t) : deriv u t=k:=is_const_of_deriv_eq_zero ddu eq t 0
  have d (t : ℝ) : HasDerivAt (fun a=>u a-a*k) 0 t:=by
    simpa only [fixed t,one_mul,sub_self] using (du t).hasDerivAt.sub ((hasDerivAt_id' t).mul_const k)
  have aff (t : ℝ) : u t=u 0+t*k:=by
    have h:=is_const_of_deriv_eq_zero (fun x=>(d x).differentiableAt) (fun x=>(d x).deriv) t 0
    change u t-t*k=u 0-0*k at h;linarith only [h]
  have zk : k=0:=by
    by_cases hk : k=0
    · exact hk
    have a:=aff ((C+1-u 0)/k)
    rw [div_mul_cancel₀ _ hk] at a
    have e:=le_trans (le_abs_self _) (bound ((C+1-u 0)/k))
    linarith
  intro t;exact ⟨(fixed t).trans zk,by rw [aff t,zk,mul_zero,add_zero]⟩

/-- The mixed Poisson obstruction on the entire angular cover. Under
the stated global C³ regularity, the constant-source equation and the three
uniform bounds, the normalized scalar is independent of all real longitudes. -/
theorem whole_cover_axial_symmetry {q : ℝ → ℝ → ℝ} {ω K C : ℝ} (nw : ω≠0)
    (h : shellCoverSolution q ω K C) (reg : ∀ z∈shellStrip,ContDiffAt ℝ 3 (Function.uncurry q) z) :
    ∀ s∈Ioo 0 Real.pi,∀ t,shellP q s t=0 ∧ q s t=q s 0 := by
  obtain ⟨mass,data⟩:=shell_longitude_global_data h nw reg
  have zero:=shell_finite_mass_rigidity (shellP q) ω C nw (fun z hz=>(data z hz).1)
    (fun z hz=>(data z hz).2.1) (fun z hz=>(data z hz).2.2) mass
  intro s hs
  have mem (t : ℝ) : (s,t)∈shellStrip:=⟨hs,mem_univ _⟩
  have sl (t : ℝ) : HasDerivAt (fun a=>(s,a)) (0,1) t:=(hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  apply bounded_affine_longitude (q s) C
  · intro t
    have d:=((reg (s,t) (mem t)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (sl t)
    exact d.differentiableAt
  · intro t
    have d:=((data (s,t) (mem t)).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (sl t)
    exact d.differentiableAt
  · exact fun t=>zero (s,t) (mem t)
  · exact fun t=>(h (s,t) (mem t)).2.2.1
end
end Ericksen.Plane.Dilation
