import Ericksen.AffineShiftRigidity
namespace Ericksen.OneTwist
noncomputable section
open Set
open scoped BigOperators

/-- Clearing the positive radial powers in (N3) with the two pure second
derivatives from (N2) gives the unnormalized (N6), without taking a sign
or a square root of the profile curvature. -/
theorem null_shift_identity {x z d F K G U ν : ℝ} (hx : 0<x)
    (n3 : U^2*(2*d*z/x^3+3*F/(4*(Real.sqrt x)^5)+G)=ν*(K/Real.sqrt x)) :
    (U/x)^2 * ((Real.sqrt x)^5*G + 2*d/Real.sqrt x*z + 3/4*F) = ν*K := by
  have sq := Real.sq_sqrt hx.le
  have nz := (Real.sqrt_pos.mpr hx).ne'
  generalize Real.sqrt x = r at *
  rw [← sq] at n3 ⊢
  field_simp [nz] at n3 ⊢
  apply mul_left_cancel₀ (pow_ne_zero 6 nz)
  linear_combination n3

/-- A finite separated representation of U gives one finite complex
function space containing all sections of U divided by the radius. -/
theorem null_scaled_section_space {a b u v : ℝ} (U : ℝ → ℝ → ℝ)
    {n : ℕ} (c : Fin n → ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (repr : ∀ x∈Ioo a b, ∀ z∈Ioo u v, U x z = ∑ i, c i x*f i z) :
    ∃ E : Submodule ℂ (Ioo u v → ℂ), Module.Finite ℂ E ∧
      ∀ x : Ioo a b, (fun z : Ioo u v => ((U x z / x.val : ℝ) : ℂ)) ∈ E := by
  let g (i : Fin n) (z : Ioo u v) : ℂ := f i z
  refine ⟨Submodule.span ℂ (range g),(Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (finite_range g)),?_⟩
  intro x
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i => ((c i x / x.val : ℝ) : ℂ),?_⟩
  funext z
  simp [Finset.sum_apply,g,repr x x.property z z.property,Finset.sum_div,mul_div_assoc,div_mul_eq_mul_div]

/-- In (N6), a finite separated expansion of U and nonzero profile curvature
force zero residual translation d and the inverse five-halves power law for
the horizontal second derivative, on the original positive interval. -/
theorem null_shift_coefficients {a b u v d ν : ℝ} (pa : 0≤a) (ab : a<b) (uv : u<v)
    (nu : ν≠0) (F G : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (curv : ∀ z∈Ioo u v, deriv (deriv F) z≠0) (cg : ContinuousOn G (Ioo a b))
    (cu : ∀ x∈Ioo a b, ContinuousOn (U x) (Ioo u v))
    {n : ℕ} (c : Fin n → ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (repr : ∀ x∈Ioo a b, ∀ z∈Ioo u v, U x z = ∑ i, c i x*f i z)
    (n6 : ∀ x∈Ioo a b, ∀ z∈Ioo u v,
      (U x z/x)^2*((Real.sqrt x)^5*G x+2*d/Real.sqrt x*z+3/4*F z)=ν*deriv (deriv F) z) :
    d=0 ∧ ∃ g : ℝ, ∀ x∈Ioo a b, G x=g/(Real.sqrt x)^5 := by
  let A := fun x => 4/3*((Real.sqrt x)^5*G x)
  let B := fun x => 4/3*(2*d/Real.sqrt x)
  let q (x : Ioo a b) (z : Ioo u v) : ℂ := (U x z/x.val : ℝ)
  obtain ⟨E,inst,mem⟩ := null_scaled_section_space U c f repr
  have xpos (x : ℝ) (h : x∈Ioo a b) : 0 < Real.sqrt x := Real.sqrt_pos.mpr (pa.trans_lt h.1)
  obtain ⟨p,hp⟩ := exists_between uv
  have law := connected_affine_shifts F A B curv
    (continuousOn_const.mul ((Real.continuous_sqrt.pow 5).continuousOn.mul cg))
    (continuousOn_const.mul (continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun x h => (xpos x h).ne'))) q
    (fun x => Complex.continuous_ofReal.comp ((continuousOn_iff_continuous_restrict.mp (cu x x.property)).div_const _)) E mem
    (fun z => ((4/3*ν*deriv (deriv F) z : ℝ) : ℂ)) ⟨p,hp⟩
    (by change ((4/3*ν*deriv (deriv F) p : ℝ) : ℂ) ≠ 0
        exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (4/3:ℝ)≠0) nu) (curv p hp))
    (by
      intro x z; dsimp only [q,A,B]; norm_cast
      linear_combination (4/3:ℝ)*n6 x x.property z z.property)
  obtain ⟨x,hx⟩ := exists_between ab
  obtain ⟨y,hy⟩ := exists_between hx.2
  have hy' : y∈Ioo a b := ⟨hx.1.trans hy.1,hy.2⟩
  have diff : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt (pa.trans hx.1.le) hy.1
  have e := (law x hx y hy').2
  dsimp [B] at e
  field_simp [(xpos x hx).ne',(xpos y hy').ne'] at e
  refine ⟨?_, (Real.sqrt x)^5*G x,?_⟩
  · rcases e with eq | eq
    · exact (diff.ne eq.symm).elim
    · linarith
  · intro t ht
    have eq := (law t ht x hx).1
    dsimp [A] at eq
    apply (eq_div_iff (pow_ne_zero 5 (xpos t ht).ne')).mpr
    linarith [mul_comm (G t) ((Real.sqrt t)^5)]

end
end Ericksen.OneTwist
