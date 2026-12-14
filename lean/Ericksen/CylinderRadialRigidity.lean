import Ericksen.CylinderSlopeSpectrum

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- Radial component of a fixed horizontal vector at angle θ. -/
def radialWave (a b θ : ℝ) := a * Real.cos θ + b * Real.sin θ

private theorem wave_derivative (a b p u x : ℝ) :
    HasDerivAt (fun t => radialWave a b (p*t+u)) (radialWave (p*b) (-p*a) (p*x+u)) x := by
  have h := ((hasDerivAt_id x).const_mul p).add_const u
  convert (h.cos.const_mul a).add (h.sin.const_mul b) using 1
  simp [radialWave]
  ring

/-- Two angular waves that agree locally at different squared frequencies
have zero common value. Either frequency may be zero. -/
theorem radial_wave_frequency_cut (a b c d p q u v x : ℝ) (freq : p^2 ≠ q^2)
    (eq : (fun t => radialWave a b (p*t+u)) =ᶠ[𝓝 x] fun t => radialWave c d (q*t+v)) :
    radialWave a b (p*x+u) = 0 := by
  have val := eq.self_of_nhds
  have first : (fun t => radialWave (p*b) (-p*a) (p*t+u)) =ᶠ[𝓝 x]
      fun t => radialWave (q*d) (-q*c) (q*t+v) := by
    filter_upwards [eq.eventuallyEq_nhds] with y h
    exact (wave_derivative a b p u y).deriv.symm.trans (h.deriv_eq.trans (wave_derivative c d q v y).deriv)
  have sec := (wave_derivative (p*b) (-p*a) p u x).deriv.symm.trans
    (first.deriv_eq.trans (wave_derivative (q*d) (-q*c) q v x).deriv)
  apply (mul_eq_zero.mp (show (p^2-q^2)*radialWave a b (p*x+u)=0 from ?_)).resolve_left (sub_ne_zero.mpr freq)
  dsimp only at val
  unfold radialWave at val sec ⊢
  linear_combination -sec-q^2*val

/-- Vanishing on an angular germ tests both Cartesian coefficients. -/
theorem radial_wave_germ_coefficients (a b p v x : ℝ) (hp : p ≠ 0)
    (eq : (fun t => radialWave a b (p*t+v)) =ᶠ[𝓝 x] fun _ => 0) : a=0 ∧ b=0 := by
  have value := eq.self_of_nhds
  have deriv := (wave_derivative a b p v x).deriv.symm.trans (eq.deriv_eq.trans (hasDerivAt_const x (0:ℝ)).deriv)
  let t := p*x+v
  change a*Real.cos t + b*Real.sin t = 0 at value
  change p*b*Real.cos t + -p*a*Real.sin t = 0 at deriv
  have v' : b*Real.cos t-a*Real.sin t=0 := (mul_eq_zero.mp (by linear_combination deriv : p*(b*Real.cos t-a*Real.sin t)=0)).resolve_left hp
  constructor
  · linear_combination Real.cos t*value-Real.sin t*v'-a*Real.sin_sq_add_cos_sq t
  · linear_combination Real.sin t*value+Real.cos t*v'-b*Real.sin_sq_add_cos_sq t

/-- The horizontal radial velocity of a Euclidean Killing field with spin
w and translational part v in cylinder coordinates. -/
def radialVelocity (w v : V) (θ z : ℝ) :=
  radialWave (v 0+w 1*z) (v 1-w 0*z) θ

/-- A radial match in logarithmic radius and angle forces zero radial
velocity throughout a neighborhood if there is shear or nonunit winding. -/
theorem matched_radial_velocity_zero (w v W V' o : V) (A M K E δ : ℝ) (pos : 0<A)
    (nonaff : K ≠ 0 ∨ M^2 ≠ 1)
    (eq : ∀ᶠ q : V in 𝓝 o, A*radialVelocity w v (q 1) (q 2) =
      radialVelocity W V' (M*q 1+K*q 0+δ) (E*q 2)) :
    ∀ᶠ q : V in 𝓝 o, radialVelocity w v (q 1) (q 2)=0 ∧
      radialVelocity W V' (M*q 1+K*q 0+δ) (E*q 2)=0 := by
  filter_upwards [eventually_eventually_nhds.mpr eq] with q near
  let p : ℝ := if K=0 then 1 else 0
  let f := M*p+K
  have cut : p^2 ≠ f^2 := by
    by_cases hk : K=0
    · simpa [p,f,hk,ne_comm] using nonaff.resolve_left (not_not_intro hk)
    · simp [f,p,hk,eq_comm]
  let path := fun s : ℝ => (![q 0+s,q 1+p*s,q 2] : V)
  have ct : Continuous path := by apply continuous_pi; intro i; fin_cases i <;> dsimp [path] <;> fun_prop
  have base : path 0=q := by ext i; fin_cases i <;> simp [path]
  have along := ct.continuousAt.tendsto.eventually (base.symm ▸ near)
  let a := v 0+w 1*q 2
  let b := v 1-w 0*q 2
  let c := V' 0+W 1*(E*q 2)
  let d := V' 1-W 0*(E*q 2)
  let θ := M*q 1+K*q 0+δ
  have waves : (fun s => radialWave (A*a) (A*b) (p*s+q 1)) =ᶠ[𝓝 0]
      fun s => radialWave c d (f*s+θ) := by
    filter_upwards [along] with s h
    change A*radialWave a b (q 1+p*s)=radialWave c d (M*(q 1+p*s)+K*(q 0+s)+δ) at h
    rw [show f*s+θ=M*(q 1+p*s)+K*(q 0+s)+δ by dsimp [f,θ]; ring,←h,add_comm (p*s)]
    simp [radialWave,mul_add,mul_assoc]
  have zero := radial_wave_frequency_cut _ _ _ _ _ _ _ _ _ cut waves
  simp only [mul_zero,zero_add] at zero
  have source : radialVelocity w v (q 1) (q 2)=0 := by
    apply (mul_eq_zero.mp (show A*radialWave a b (q 1)=0 from ?_)).resolve_left pos.ne'
    simpa only [radialWave,mul_add,mul_assoc] using zero
  exact ⟨source,by rw [←mem_of_mem_nhds near,source,mul_zero]⟩

/-- A vanishing radial component on an open log-polar parameter germ
centers the rotation on the axis, leaving its axial translation free. -/
theorem radial_velocity_centers_axis (w v o : V) (M K E δ : ℝ) (hm : M≠0) (he : E≠0)
    (zero : ∀ᶠ q : V in 𝓝 o, radialVelocity w v (M*q 1+K*q 0+δ) (E*q 2)=0) :
    w 0=0 ∧ w 1=0 ∧ v 0=0 ∧ v 1=0 := by
  let path := fun z : ℝ => (![o 0,o 1,z] : V)
  have ct : Continuous path := by apply continuous_pi; intro i; fin_cases i <;> dsimp [path] <;> fun_prop
  have mark : path (o 2)=o := by ext i; fin_cases i <;> rfl
  have coeff : ∀ᶠ z in 𝓝 (o 2), v 0+w 1*(E*z)=0 ∧ v 1-w 0*(E*z)=0 := by
    filter_upwards [ct.continuousAt.tendsto.eventually (mark.symm ▸ (eventually_eventually_nhds.mpr zero))] with z hz
    let row := fun t : ℝ => (![o 0,t,z] : V)
    have cr : Continuous row := by apply continuous_pi; intro i; fin_cases i <;> dsimp [row] <;> fun_prop
    have e := cr.continuousAt (x:=o 1) |>.tendsto |>.eventually hz
    apply radial_wave_germ_coefficients _ _ M (K*o 0+δ) (o 1) hm
    filter_upwards [e] with t ht
    simpa only [radialVelocity,add_assoc] using ht
  have c0 := coeff.mono fun _ h => h.1
  have c1 := coeff.mono fun _ h => h.2
  have h0 : w 1*E=0 := by
    have h := ((((hasDerivAt_id (o 2)).const_mul E).const_mul (w 1)).const_add (v 0)).deriv
    exact (by simpa using h.symm.trans ((Filter.EventuallyEq.deriv_eq c0).trans (hasDerivAt_const _ _).deriv))
  have h1 : -(w 0*E)=0 := by
    have h := ((((hasDerivAt_id (o 2)).const_mul E).const_mul (w 0)).const_sub (v 1)).deriv
    exact (by simpa using h.symm.trans ((Filter.EventuallyEq.deriv_eq c1).trans (hasDerivAt_const _ _).deriv))
  have hy := (mul_eq_zero.mp h0).resolve_right he
  have hx := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right he
  exact ⟨hx,hy,by simpa [hy] using (mem_of_mem_nhds coeff).1,by simpa [hx] using (mem_of_mem_nhds coeff).2⟩

end
end Ericksen.Plane
