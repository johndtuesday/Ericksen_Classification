import Ericksen.OrbitLaurent
import Mathlib.Analysis.Calculus.MeanValue

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Polynomial

/-- The two flat-curvature combinations for distinct positive planar stretches separate into the two pure second derivatives. -/
theorem separate_curvatures {d₁ d₂ X Y : ℝ} (hne : d₁≠d₂) (flat : X+Y=0)
    (weighted : d₂*X+d₁*Y=0) : X=0 ∧ Y=0 := by
  have h : (d₁-d₂)*X=0 := by linear_combination d₁*flat-weighted
  have z := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨z,by linarith⟩

/-- A scalar with vanishing second derivative is a single affine function on the open connected interval. -/
theorem affine_of_second_zero {f : ℝ → ℝ} {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (diff : ∀ x∈I,DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x)
    (zero : ∀ x∈I,deriv (deriv f) x=0) : ∃ a b : ℝ,∀ x∈I,f x=a*x+b := by
  obtain ⟨a,da⟩:=op.exists_is_const_of_deriv_eq_zero conn (fun x hx => (diff x hx).2.differentiableWithinAt) zero
  obtain ⟨b,eq⟩:=op.exists_eq_add_of_deriv_eq (g:=fun t : ℝ => a*t) conn
    (fun x hx => (diff x hx).1.differentiableWithinAt)
    (fun x _ => ((hasDerivAt_id x).const_mul a).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [da x hx]; simpa using (((hasDerivAt_id x).const_mul a).deriv.symm))
  exact ⟨a,b,fun _ hx => eq hx⟩

/-- Three affine reciprocal profiles satisfying the harmonic-mean identity on an interval have proportional endpoint profiles. -/
theorem harmonic_affines_proportional (a b c d e f : ℝ)
    (law : ∀ᶠ t in 𝓝 (0:ℝ),2*(a+b*t)*(c+d*t)=(e+f*t)*((a+b*t)+(c+d*t))) :
    a*d=b*c := by
  let A : ℝ[X] := C a+C b*X; let B : ℝ[X] := C c+C d*X; let H : ℝ[X] := C e+C f*X
  have poly : C 2*A*B=H*(A+B) := by
    apply eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0:ℝ)
    filter_upwards [law] with t ht
    simpa [A,B,H] using ht
  have all (t : ℝ) : 2*(a+b*t)*(c+d*t)=(e+f*t)*((a+b*t)+(c+d*t)) := by
    simpa [A,B,H] using congrArg (eval t) poly
  have k0 : 2*a*c=e*(a+c) := by simpa using all 0
  have k1 : 2*(a*d+b*c)=f*(a+c)+e*(b+d) := by linear_combination (all 1-all (-1))/2
  have k2 : 2*b*d=f*(b+d) := by linear_combination (all 1+all (-1))/2-k0
  have sq : (a*d-b*c)^2=0 := by
    linear_combination (-(b+d)^2*k0+(a+c)*(b+d)*k1-(a+c)^2*k2)/2
  exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp sq)

/-- Integrates both reciprocal-flatness equations on the entire positive rectangle. The constants permit one or both coordinate slopes to vanish. -/
theorem reciprocal_flat_rectangle (w : ℝ → ℝ → ℝ) {I J : Set ℝ} {x₀ y₀ : ℝ}
    (oi : IsOpen I) (oj : IsOpen J) (ci : Convex ℝ I) (cj : Convex ℝ J) (xi : x₀∈I) (yj : y₀∈J)
    (pos : ∀ x∈I,∀ y∈J,0<w x y)
    (horizontal : ∀ y∈J,∀ x∈I,let g:=fun t => w t y
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧ deriv (deriv g) x=0)
    (vertical : ∀ x∈I,∀ y∈J,let g:=fun t => (w x t)⁻¹
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (deriv g) y ∧ deriv (deriv g) y=0) :
    ∃ a b c d : ℝ,(∀ y∈J,0<c*y+d) ∧ ∀ x∈I,∀ y∈J,w x y=(a*x+b)/(c*y+d) := by
  have row (y) (hy : y∈J) := affine_of_second_zero (f:=fun t => w t y) oi ci.isPreconnected
    (fun x hx => ⟨(horizontal y hy x hx).1,(horizontal y hy x hx).2.1⟩) (fun x hx => (horizontal y hy x hx).2.2)
  have col (x) (hx : x∈I) : ∃ s : ℝ,∀ y∈J,(w x y)⁻¹=(w x y₀)⁻¹+s*(y-y₀) := by
    obtain ⟨s,b,h⟩:=affine_of_second_zero (f:=fun t => (w x t)⁻¹) oj cj.isPreconnected
      (fun y hy => ⟨(vertical x hx y hy).1,(vertical x hx y hy).2.1⟩) (fun y hy => (vertical x hx y hy).2.2)
    exact ⟨s,fun y hy => by rw [h y hy,h y₀ yj]; ring⟩
  obtain ⟨s,base⟩:=col x₀ xi
  obtain ⟨a,b,numer⟩:=row y₀ yj
  let k:=w x₀ y₀
  have pk : 0<k := pos _ xi _ yj
  have denom (y) (hy : y∈J) : (k*s)*y+(1-k*s*y₀)=k*(w x₀ y)⁻¹ := by
    rw [base y hy]; change _=k*(k⁻¹+s*(y-y₀))
    field_simp [pk.ne']; ring
  refine ⟨a,b,k*s,1-k*s*y₀,fun y hy => denom y hy ▸ mul_pos pk (inv_pos.mpr (pos _ xi _ hy)),?_⟩
  intro x hx y hy
  let m:=(x₀+x)/2
  have hm : m∈I := by
    have h:=ci xi hx (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1; dsimp [m]; ring
  obtain ⟨d,ex⟩:=col x hx
  obtain ⟨f,em⟩:=col m hm
  have harm (z) (hz : z∈J) : 2*(w x₀ z)⁻¹*(w x z)⁻¹=(w m z)⁻¹*((w x₀ z)⁻¹+(w x z)⁻¹) := by
    obtain ⟨A,B,L⟩:=row z hz
    dsimp only at L
    field_simp [(pos _ xi _ hz).ne',(pos _ hx _ hz).ne',(pos _ hm _ hz).ne']
    rw [L _ xi,L _ hx,L _ hm]; dsimp [m]; ring
  have ct : Tendsto (fun t : ℝ => y₀+t) (𝓝 0) (𝓝 y₀) := by
    simpa using (continuous_const.add (continuous_id (X:=ℝ))).continuousAt (x:=0) |>.tendsto
  have rel := harmonic_affines_proportional (w x₀ y₀)⁻¹ s (w x y₀)⁻¹ d (w m y₀)⁻¹ f (by
    filter_upwards [ct.eventually (oj.mem_nhds yj)] with t ht
    have h:=harm (y₀+t) ht
    rw [base _ ht,ex _ ht,em _ ht] at h
    simpa using h)
  rw [eq_div_iff (by rw [denom _ hy]; exact (mul_pos pk (inv_pos.mpr (pos _ xi _ hy))).ne'),← numer _ hx,denom _ hy,base _ hy]
  have wy:=ex y hy
  change k⁻¹*d=s*(w x y₀)⁻¹ at rel
  change w x y*(k*(k⁻¹+s*(y-y₀)))=w x y₀
  field_simp [pk.ne',(pos _ hx _ yj).ne'] at rel
  field_simp [(pos _ hx _ hy).ne',(pos _ hx _ yj).ne'] at wy
  rw [mul_add,mul_inv_cancel₀ pk.ne',← mul_assoc,mul_comm k s,← rel]
  linear_combination -wy

end
end Ericksen.Plane
