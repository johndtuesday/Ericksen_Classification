import Ericksen.RegularGaussProfiles
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
noncomputable section

/-- The signed shift roots have actual one-variable derivatives at every
point of the selected interval, since the underlying shift derivatives
are nonzero and smooth on both axes. -/
theorem signed_profile_regularity {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) :
    (∀ x∈Ioo (-r) r,DifferentiableAt ℝ (signedShiftX s P Q) x) ∧
    (∀ y∈Ioo (-r) r,DifferentiableAt ℝ (signedShiftY s P Q (d₃-d₁) (d₃-d₂)) y) := by
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr square.radius,square.radius⟩
  constructor
  · intro x hx
    have h:=square.onSquare x hx 0 hz
    have q:=pd_smooth h.2.2.1.firstAxis.2.1 1
    exact ((shear_root_derivative (rectangle_reading_derivatives (q.differentiableAt (by decide))).1 h.2.2.2.2.1).const_mul _).differentiableAt
  · intro y hy
    have h:=square.onSquare 0 hz y hy
    have p:=pd_smooth h.2.2.1.secondAxis.2.1 2
    exact ((shear_root_derivative (rectangle_reading_derivatives (p.differentiableAt (by decide))).2 h.2.2.2.1).const_mul _).differentiableAt

/-- Differentiating f²=mz+nz² gives S z'=2fzT. In particular both S
and z' are nonzero at an active mark; z is a valid local coordinate. -/
theorem quadratic_profile_speed {f z : ℝ → ℝ} {x T m n : ℝ} (df : HasDerivAt f (z x*T) x)
    (dz : DifferentiableAt ℝ z x) (h : (fun t=>f t^2) =ᶠ[𝓝 x] fun t=>m*z t+n*(z t)^2)
    (fn : f x≠0) (zn : z x≠0) (tn : T≠0) :
    (m+2*n*z x)≠0 ∧ deriv z x≠0 ∧ deriv z x=2*f x*z x*T/(m+2*n*z x) := by
  have d:=(df.pow 2).unique ((((dz.hasDerivAt.const_mul m).add ((dz.hasDerivAt.pow 2).const_mul n))).congr_of_eventuallyEq h)
  have e : (m+2*n*z x)*deriv z x=2*f x*z x*T:=by linear_combination -d
  have nonzero : (m+2*n*z x)*deriv z x≠0:=e ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero fn) zn) tn
  refine ⟨left_ne_zero_of_mul nonzero,right_ne_zero_of_mul nonzero,?_⟩
  apply (eq_div_iff (left_ne_zero_of_mul nonzero)).mpr
  simpa [mul_comm] using e

/-- Substituting z'=2fzT/S and its differentiated quotient into the
curvature reading gives the numerator D=m²+10mnz+8n²z² on p. 87. -/
theorem quadratic_curvature_substitution {f z T m n c : ℝ} (fn : f≠0) (zn : z≠0)
    (sn : m+2*n*z≠0) (h : f^2=m*z+n*z^2) :
    let S:=m+2*n*z
    let D:=m^2+10*m*n*z+8*n^2*z^2
    let speed:=2*f*z*T/S
    let acc:=((2*(z*T)*z*T+2*f*speed*T+2*f*z*(c*z^2))*S-2*f*z*T*(2*n*speed))/S^2
    (acc/(2*z)-3/4*(speed/z)^2-(z*T)*speed/(4*f*z))/f=c*z^2/S-z*T^2*D/(2*f*S^3) := by
  dsimp only
  linear_combination (norm := (field_simp [sn,fn,zn];ring))
    (-(T^2)*(m+6*n*z)/(f*(m+2*n*z)^3))*h

/-- The one-variable curvature formula for an actual quadratic profile.
The second derivative of the signed root is derived by differentiating
the first-order quotient on a neighborhood. -/
theorem quadratic_profile_curvature {f z T : ℝ → ℝ} {x m n c : ℝ}
    (localData : ∀ᶠ t in 𝓝 x,0<f t ∧ z t≠0 ∧ T t≠0 ∧ HasDerivAt f (z t*T t) t ∧
      HasDerivAt T (c*z t^2) t ∧ DifferentiableAt ℝ z t ∧ f t^2=m*z t+n*z t^2) :
    let S:=m+2*n*z x
    let D:=m^2+10*m*n*z x+8*n^2*(z x)^2
    S≠0 ∧ deriv z x≠0 ∧ deriv z x=2*f x*z x*T x/S ∧
      shearCurvatureProfile f z x=c*z x^2/S-z x*T x^2*D/(2*f x*S^3) := by
  intro S D
  have speeds := (eventually_eventually_nhds.mpr localData).mono fun t loc=>by
    obtain ⟨p,q,nt,df,_,dz,_⟩:=loc.self_of_nhds
    exact quadratic_profile_speed df dz (loc.mono fun _ h=>h.2.2.2.2.2.2) p.ne' q nt
  obtain ⟨sn,dn,spd⟩:=speeds.self_of_nhds
  obtain ⟨p,q,nt,df,dT,dz,square⟩:=localData.self_of_nhds
  have dz':=dz.hasDerivAt
  have top:=(((df.const_mul 2).mul dz').mul dT)
  have bottom:=(dz'.const_mul (2*n)).const_add m
  have acc:=((top.div bottom sn).congr_of_eventuallyEq (speeds.mono fun _ h=>h.2.2)).deriv
  refine ⟨sn,dn,spd,?_⟩
  unfold shearCurvatureProfile
  rw [acc,df.deriv,spd]
  convert quadratic_curvature_substitution (T:=T x) (c:=c) p.ne' q sn square using 1 <;> dsimp [S,D] <;> ring
end
end Ericksen.OneTwist
