import Ericksen.NullLapseTransport
namespace Ericksen.OneTwist
noncomputable section
open Set

/-- The two measured rows of (N4) give a single integration constant in
(N5) on a connected open rectangle at fixed time. The inputs specify both
partial derivatives of the actual three functions in (N5). -/
theorem null_curvature_primitive {a b u v : ℝ} (ab : a<b) (uv : u<v)
    (U C S : ℝ → ℝ → ℝ)
    (rows : ∀ x∈Ioo a b, ∀ z∈Ioo u v, ∃ cx sx cz sz : ℝ,
      HasDerivAt (fun y => C y z) cx x ∧ HasDerivAt (fun y => S y z) sx x ∧
      HasDerivAt (fun y => U y z) (2*(cx+S x z*sx)) x ∧
      HasDerivAt (C x) cz z ∧ HasDerivAt (S x) sz z ∧ HasDerivAt (U x) (2*(cz+S x z*sz)) z) :
    ∃ Λ : ℝ, ∀ x∈Ioo a b, ∀ z∈Ioo u v,U x z=2*C x z+(S x z)^2+Λ := by
  obtain ⟨p,hp⟩ := exists_between ab
  obtain ⟨q,hq⟩ := exists_between uv
  let R := fun x z => U x z - 2*C x z - (S x z)^2
  have zero (x) (hx : x∈Ioo a b) (z) (hz : z∈Ioo u v) :
      HasDerivAt (fun y => R y z) 0 x ∧ HasDerivAt (R x) 0 z := by
    obtain ⟨cx,sx,cz,sz,hc,hs,hu,kc,ks,ku⟩ := rows x hx z hz
    constructor
    · apply ((hu.sub (hc.const_mul 2)).sub (hs.pow 2)).congr_deriv; ring
    · apply ((ku.sub (kc.const_mul 2)).sub (ks.pow 2)).congr_deriv; ring
  refine ⟨R p q,?_⟩; intro x hx z hz
  have e := (null_interval_constant hp (fun y hy => (zero y hy z hz).1) x hx).trans
    (null_interval_constant hq (fun s hs => (zero p hp s hs).2) z hz)
  dsimp [R] at e ⊢; linarith

/-- Integrating the inverse five-halves power law on a positive interval
gives an affine function plus a single inverse-square-root term. The latter
can be absorbed into the vertical profile in (N2). -/
theorem null_integrated_horizontal_profile {a b g : ℝ} (pa : 0≤a) (ab : a<b)
    (G D : ℝ → ℝ) (first : ∀ x∈Ioo a b,HasDerivAt G (D x) x)
    (second : ∀ x∈Ioo a b,HasDerivAt D (g/(Real.sqrt x)^5) x) :
    ∃ A B : ℝ,∀ x∈Ioo a b,G x=A*x+B+(4*g/3)/Real.sqrt x ∧ D x=A-(2*g/3)/(Real.sqrt x)^3 := by
  obtain ⟨p,hp⟩ := exists_between ab
  let V := fun x => D x + (2*g/3)/(Real.sqrt x)^3
  have vz (x) (hx : x∈Ioo a b) : HasDerivAt V 0 x := by
    have pos := pa.trans_lt hx.1
    have nz := (Real.sqrt_pos.mpr pos).ne'
    have dr := Real.hasDerivAt_sqrt pos.ne'
    apply ((second x hx).add ((hasDerivAt_const x (2*g/3)).div (dr.pow 3) (pow_ne_zero 3 nz))).congr_deriv
    field_simp [nz]; linear_combination 6*g*(Real.sqrt x)^5*Real.sq_sqrt pos.le
  let A := V p
  let R := fun x => G x - A*x - (4*g/3)/Real.sqrt x
  have rz (x) (hx : x∈Ioo a b) : HasDerivAt R 0 x := by
    have pos := pa.trans_lt hx.1
    have nz := (Real.sqrt_pos.mpr pos).ne'
    have eq : D x+(2*g/3)/(Real.sqrt x)^3=A := null_interval_constant hp vz x hx
    apply (((first x hx).sub ((hasDerivAt_id' x).const_mul A)).sub
      ((hasDerivAt_const x (4*g/3)).div (Real.hasDerivAt_sqrt pos.ne') nz)).congr_deriv
    rw [← eq]; field_simp [nz]; linear_combination 12*g*(Real.sqrt x)*Real.sq_sqrt pos.le
  refine ⟨A,R p,?_⟩; intro x hx
  have e := null_interval_constant hp rz x hx
  have v : D x+(2*g/3)/(Real.sqrt x)^3=A := null_interval_constant hp vz x hx
  dsimp only [R] at e ⊢; constructor <;> linarith

end
end Ericksen.OneTwist
