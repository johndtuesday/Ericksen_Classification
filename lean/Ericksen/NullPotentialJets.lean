import Ericksen.NullCurvatureObstruction
namespace Ericksen.OneTwist
noncomputable section
open Set Filter
open scoped Topology

/-- Horizontal and vertical potential readings in (N2) are ordinary
one-variable Cartesian derivatives in the local null chart. -/
def nullDx (w : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := deriv (fun y => w y z) x

/-- Vertical derivative in the same null chart, holding the positive lapse
coordinate fixed. -/
def nullDz (w : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := deriv (w x) z

/-- The normalized time source chi in (N4) uses the instantaneous potential,
its time derivative at fixed developing coordinates, and the residual translation. -/
def nullTimeSource (w wt : ℝ → ℝ → ℝ) (d x z : ℝ) : ℝ :=
  wt x z+x*nullDx w x z*nullDz w x z-w x z*nullDz w x z+d*nullDx w x z

/-- First and second horizontal derivatives of the separated (N2) reading at
a positive radius, with its two pure derivative coefficients evaluated. -/
theorem null_radial_jets {x d z f : ℝ} (pos : 0<x) {G H D : ℝ → ℝ}
    (g₁ : HasDerivAt G (H x) x) (g₂ : HasDerivAt H (D x) x) :
    HasDerivAt (fun y => d*z/y+f/Real.sqrt y+G y)
      (-d*z/x^2-f/(2*x*Real.sqrt x)+H x) x ∧
    HasDerivAt (fun y => -d*z/y^2-f/(2*y*Real.sqrt y)+H y)
      (2*d*z/x^3+3*f/(4*(Real.sqrt x)^5)+D x) x := by
  have dr := Real.hasDerivAt_sqrt pos.ne'
  have nz := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  constructor
  · apply ((((hasDerivAt_const x (d*z)).div (hasDerivAt_id' x) pos.ne').add
      ((hasDerivAt_const x f).div dr nz)).add g₁).congr_deriv
    generalize Real.sqrt x = r at *; rw [← sq]; field_simp [nz]; ring
  · apply ((((hasDerivAt_const x (-d*z)).div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 pos.ne')).sub
      ((hasDerivAt_const x f).div (((hasDerivAt_id' x).const_mul 2).mul dr)
      (mul_ne_zero (mul_ne_zero (by norm_num) pos.ne') nz))).add g₂).congr_deriv
    generalize Real.sqrt x = r at *; rw [← sq]; field_simp [nz]; ring

/-- Derive the four Cartesian space jets of (N2) from agreement of the
potential on the open rectangle, including the vertical derivative of w_x.
All differentiability inputs are on the one-variable profiles. -/
theorem null_spatial_potential_jets {a b u v d : ℝ} (pa : 0≤a)
    (w : ℝ → ℝ → ℝ) (F P G H D : ℝ → ℝ)
    (shape : ∀ x∈Ioo a b,∀ z∈Ioo u v,w x z=d*z/x+F z/Real.sqrt x+G x)
    (g₁ : ∀ x∈Ioo a b,HasDerivAt G (H x) x) (g₂ : ∀ x∈Ioo a b,HasDerivAt H (D x) x)
    (f₁ : ∀ z∈Ioo u v,HasDerivAt F (P z) z)
    (f₂ : ∀ z∈Ioo u v,HasDerivAt P (deriv (deriv F) z) z)
    {x z : ℝ} (hx : x∈Ioo a b) (hz : z∈Ioo u v) :
    let r := Real.sqrt x
    nullDx w x z= -d*z/x^2-F z/(2*x*r)+H x ∧
    HasDerivAt (w x) (d/x+P z/r) z ∧
    nullDx (nullDx w) x z=2*d*z/x^3+3*F z/(4*r^5)+D x ∧
    HasDerivAt (nullDx w x) (-d/x^2-P z/(2*x*r)) z ∧
    HasDerivAt (nullDz w x) (deriv (deriv F) z/r) z := by
  have dx (y) (hy : y∈Ioo a b) (t) (ht : t∈Ioo u v) :
      nullDx w y t = -d*t/y^2-F t/(2*y*Real.sqrt y)+H y := by
    have h := (null_radial_jets (d:=d) (z:=t) (f:=F t) (pa.trans_lt hy.1) (g₁ y hy) (g₂ y hy)).1
    exact (h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) (fun s hs => shape s hs t ht))).deriv
  have dz (t) (ht : t∈Ioo u v) : HasDerivAt (w x) (d/x+P t/Real.sqrt x) t := by
    have h := ((((hasDerivAt_id' t).const_mul d).div_const x).add ((f₁ t ht).div_const (Real.sqrt x))).add_const (G x)
    apply (h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun s hs => shape x hx s hs))).congr_deriv
    ring
  refine ⟨dx x hx z hz,dz z hz,?_,?_,?_⟩
  · have h := (null_radial_jets (d:=d) (z:=z) (f:=F z) (pa.trans_lt hx.1) (g₁ x hx) (g₂ x hx)).2
    exact (h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => dx y hy z hz))).deriv
  · have h := (((((hasDerivAt_id' z).const_mul (-d)).div_const (x^2)).sub
      ((f₁ z hz).div_const (2*x*Real.sqrt x))).add_const (H x))
    apply (h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (fun t ht => dx x hx t ht))).congr_deriv
    ring
  · have h := ((f₂ z hz).div_const (Real.sqrt x)).const_add (d/x)
    exact h.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (fun t ht => (dz t ht).deriv))

/-- Differentiating chi once in height gives the expanded source used by
the six-section proof. Each derivative here is the derivative of its named
function, including the mixed spatial derivative. -/
theorem null_time_source_derivative {w wt : ℝ → ℝ → ℝ} {x z d Λ s h k t : ℝ}
    (dw : HasDerivAt (w x) s z) (dx : HasDerivAt (nullDx w x) h z)
    (dz : HasDerivAt (nullDz w x) k z) (dt : HasDerivAt (wt x) t z) :
    2*nullDz (nullTimeSource w wt d) x z + (nullDz w x z)^2 + Λ =
      nullSourceReading x d Λ (w x z) (nullDx w x z) s h k t := by
  have der := (((dt.add ((dx.const_mul x).mul dz)).sub (dw.mul dz)).add (dx.const_mul d)).deriv
  change deriv (nullTimeSource w wt d x) z = _ at der
  change 2*deriv (nullTimeSource w wt d x) z+(nullDz w x z)^2+Λ=_
  rw [der,show nullDz w x z=s from dw.deriv]
  unfold nullSourceReading; ring

end
end Ericksen.OneTwist
