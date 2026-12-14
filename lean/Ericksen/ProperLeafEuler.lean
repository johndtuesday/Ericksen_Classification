import Ericksen.ProperLeafCartesian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Ericksen.OneTwist
open Set
noncomputable section

/-- Integrating the Euler equation along a local positive ray determines its
value relative to any other radius in the same interval, for every real weight. -/
theorem proper_leaf_euler_ray {a b w : ℝ} {f : ℝ → ℝ} (positive : 0≤a)
    (jet : ∀ r∈Ioo a b,HasDerivAt f (w*f r/r) r)
    {r h : ℝ} (hr : r∈Ioo a b) (hh : h∈Ioo a b) :
    f r/r^w=f h/h^w := by
  have derivZero (t) (ht : t∈Ioo a b) : HasDerivAt (fun u=>f u/u^w) 0 t := by
    have pt:=positive.trans_lt ht.1
    have nz:=(Real.rpow_pos_of_pos pt w).ne'
    have jt:=(jet t ht).div (Real.hasDerivAt_rpow_const (p:=w) (Or.inl pt.ne')) nz
    convert jt using 1
    rw [Real.rpow_sub_one pt.ne']
    field_simp; ring
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht=>(derivZero t ht).differentiableAt.differentiableWithinAt) (fun t ht=>(derivZero t ht).deriv)
  exact (hk r hr).trans (hk h hh).symm

/-- The Cartesian directional equation dH_(r,rξ)(r,rξ)=wH(r,rξ)
gives the ray derivative, including when the slope vanishes. -/
theorem proper_leaf_cartesian_euler_jet {H : ℝ × ℝ → ℝ} {r ξ w : ℝ} (nr : r≠0)
    (reg : DifferentiableAt ℝ H (r,r*ξ))
    (euler : fderiv ℝ H (r,r*ξ) (r,r*ξ)=w*H (r,r*ξ)) :
    HasDerivAt (fun t=>H (t,t*ξ)) (w*H (r,r*ξ)/r) r := by
  have line:= (hasDerivAt_id r).prodMk ((hasDerivAt_id r).mul_const ξ)
  have j:=reg.hasFDerivAt.comp_hasDerivAt r line
  simp only [id_eq,one_mul] at j
  convert j using 1
  apply (div_eq_iff nr).mpr
  rw [←euler, mul_comm (fderiv ℝ H (r,r*ξ) (1,ξ)) r]
  change _=r • fderiv ℝ H (r,r*ξ) (1,ξ)
  rw [←map_smul]
  simp

/-- On a local rectangle of radii and slopes the Cartesian Euler equation
gives a single normalized profile for each field, sampled at any radius h.
No ray is continued outside the supplied patch. -/
theorem proper_leaf_euler_section {a b l u h w : ℝ} {H : ℝ × ℝ → ℝ}
    (positive : 0≤a) (hh : h∈Ioo a b)
    (reg : ∀ r∈Ioo a b,∀ ξ∈Ioo l u,DifferentiableAt ℝ H (r,r*ξ))
    (euler : ∀ r∈Ioo a b,∀ ξ∈Ioo l u,fderiv ℝ H (r,r*ξ) (r,r*ξ)=w*H (r,r*ξ)) :
    ∀ r∈Ioo a b,∀ ξ∈Ioo l u,H (r,r*ξ)=r^w*(H (h,h*ξ)/h^w) := by
  intro r hr ξ hξ
  have q:=proper_leaf_euler_ray positive (fun t ht=>proper_leaf_cartesian_euler_jet
    (positive.trans_lt ht.1).ne' (reg t ht ξ hξ) (euler t ht ξ hξ)) hr hh
  exact ((div_eq_iff (Real.rpow_pos_of_pos (positive.trans_lt hr.1) w).ne').mp q).trans (mul_comm _ _)

end
end Ericksen.OneTwist
