import Ericksen.PhysicalProfileAlternatives
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
noncomputable section

/-- The mixed-degree coefficients z²w and zw² both vanish in an
identity on a product with two distinct nonzero samples on each axis. -/
theorem mixed_shear_coefficients {I J : Type*} {z : I → ℝ} {w : J → ℝ} {a b c d : ℝ}
    {i k : I} {j l : J} (zi : ∀ x,z x≠0) (wj : ∀ y,w y≠0) (zd : z k≠z i) (wd : w l≠w j)
    (eq : ∀ x y,a*z x*w y+b*z x^2*w y+c*z x*w y^2+d*z x^2*w y^2=0) : b=0 ∧ c=0 := by
  have row (x) (y) : a+b*z x+c*w y+d*z x*w y=0 := by
    linear_combination (norm := (field_simp [zi x,wj y];ring)) eq x y/(z x*w y)
  have cut (y) : b+d*w y=0 := by
    linear_combination (norm := (field_simp [sub_ne_zero.mpr zd];ring)) (row k y-row i y)/(z k-z i)
  have zero : d=0 := by
    linear_combination (norm := (field_simp [sub_ne_zero.mpr wd];ring)) (cut l-cut j)/(w l-w j)
  subst d;simp only [zero_mul,add_zero] at row cut
  exact ⟨cut j,by linear_combination (norm := (field_simp [sub_ne_zero.mpr wd];ring)) (row i l-row i j)/(w l-w j)⟩

/-- For both row-A profiles the two sign constraints force opposite
spectral gaps; the coefficient of z²w then has an impossible sign.
The inputs retain the actual signed scalings at a single point. -/
theorem paired_linear_sign_impossible {a b ε η m k l p q : ℝ} (an : a≠0) (bn : b≠0)
    (es : ε^2=1) (ns : η^2=1) (pp : 0<p) (pq : 0<q)
    (xpos : 0<m*(ε/2*q)) (ypos : 0<k*(η*a/(2*b)*p))
    (sx : 0<(4*η*l)*(ε/2*q)) (sy : 0<(-4*ε*b^2*l/a^2)*(η*a/(2*b)*p))
    (co : 3*(b-a)*m*k=16*b*l) : False := by
  let t:=ε*η*l
  have pt : 0<t := by
    apply pos_of_mul_pos_left (b:=2*q) _ (by positivity)
    convert sx using 1 <;> dsimp [t] <;> ring
  have neg : 0< -(a*b*t) := by
    apply pos_of_mul_pos_left (b:=2*p/a^2) _ (by positivity)
    convert sy using 1 <;> dsimp [t] <;> field_simp [an,bn] <;> ring
  have ab : a*b<0:=neg_of_mul_neg_left (neg_pos.mp neg) pt.le
  have me : 0<m*ε := by
    apply pos_of_mul_pos_left (b:=q/2) _ (by positivity)
    convert xpos using 1 <;> ring
  have kn : 0<k*η*(a*b) := by
    apply pos_of_mul_pos_left (b:=p/(2*b^2)) _ (by positivity)
    convert ypos using 1 <;> field_simp [bn] <;> ring
  have product : 0<(m*k*l)*(a*b) := by
    have h:=mul_pos (mul_pos me kn) pt
    have eq : m*ε*(k*η*(a*b))*t=(m*k*l)*(a*b)*(ε^2*η^2):=by dsimp [t];ring
    simpa only [eq,es,ns,one_mul,mul_one] using h
  have opposite : m*k*l<0:=neg_of_mul_pos_left product ab.le
  have gap : 0<(b-a)*b:=by nlinarith [sq_pos_of_ne_zero bn]
  have bad:=mul_neg_of_neg_of_pos opposite gap
  have e : (m*k*l)*((b-a)*b)=16/3*(b*l)^2:=by linear_combination (b*l/3)*co
  rw [e] at bad;nlinarith [sq_nonneg (b*l)]

/-- The mixed-degree conditions of the measured Gauss equation for the
quadratic coefficients of any pair of active one-variable profiles. -/
theorem quadratic_mixed_coefficients {f z T g w W : ℝ → ℝ} {r mx nx ux vx my ny uy vy cx cy A B C D : ℝ}
    (hr : 0<r) (px : oneVariableProfile f z T mx nx ux vx cx r) (py : oneVariableProfile g w W my ny uy vy cy r)
    (row : ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r,A*shearCurvatureProfile f z x*w y+B*z x*shearCurvatureProfile g w y+
      C*f x^2*w y^2+D*z x^2*g y^2=0) : A*vx+D*my=0 ∧ B*vy+C*mx=0 := by
  let I:=Ioo (-r) r
  have hz : 0∈I:=⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨i,hi,zi⟩:=distinct_shift_values hr (measured_rational_profile px hz).2.1 (px 0 hz).2.2.2.2.2.1.hasDerivAt
  obtain ⟨j,hj,wj⟩:=distinct_shift_values hr (measured_rational_profile py hz).2.1 (py 0 hz).2.2.2.2.2.1.hasDerivAt
  refine mixed_shear_coefficients (z:=fun x : I=>z x) (w:=fun y : I=>w y) (i:=⟨0,hz⟩) (k:=⟨i,hi⟩)
    (j:=⟨0,hz⟩) (l:=⟨j,hj⟩) (a:=A*ux+B*uy) (d:=C*nx+D*ny)
    (fun x=>(px x x.2).2.1) (fun y=>(py y y.2).2.1) zi wj (fun x y=>?_ )
  have h:=row x x.2 y y.2
  obtain ⟨p,rx⟩:=(px x x.2).2.2.2.2.2.2
  obtain ⟨q,ry⟩:=(py y y.2).2.2.2.2.2.2
  rw [p,rx,q,ry] at h
  linear_combination h
end
end Ericksen.OneTwist
