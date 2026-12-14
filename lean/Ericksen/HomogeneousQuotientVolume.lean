import Ericksen.CylinderPressureAmplitude

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local

/-- Primitive of the homogeneous quotient volume density for a positive
quadratic angular norm. -/
theorem quadratic_volume_primitive (α γ κ x : ℝ) (ha : 0<α) (hk : 0<κ) (hn : 0<α+γ*x^2) :
    HasDerivAt (fun t : ℝ => t/(κ*α*Real.sqrt (α+γ*t^2)))
      (1/(κ*(Real.sqrt (α+γ*x^2))^3)) x := by
  have dx := hasDerivAt_id x
  have dn := (((dx.pow 2).const_mul γ).const_add α)
  have root := (Real.hasDerivAt_sqrt hn.ne').comp x dn
  have den := root.const_mul (κ*α)
  have nz := (mul_pos (mul_pos hk ha) (Real.sqrt_pos.mpr hn)).ne'
  convert dx.div den nz using 1
  dsimp
  have sq := Real.sq_sqrt hn.le
  field_simp [hk.ne',ha.ne',(Real.sqrt_pos.mpr hn).ne']
  linear_combination (norm := ring_nf) -2*κ^2*α*(Real.sqrt (α+γ*x^2))^3*sq

/-- Integrating spherical volume on the full angular interval and using
both boundary values removes the integration constant and calibrates the
axial stretch. Only continuity is required at the endpoints. -/
theorem homogeneous_quotient_volume (α γ κ : ℝ) (y : ℝ → ℝ) (ha : 0<α) (hk : 0<κ)
    (normpos : ∀ x ∈ Icc (-1:ℝ) 1,0<α+γ*x^2) (ct : ContinuousOn y (Icc (-1) 1))
    (volume : ∀ x ∈ Ioo (-1:ℝ) 1,HasDerivAt y (1/(κ*(Real.sqrt (α+γ*x^2))^3)) x)
    (south : y (-1)= -1) (north : y 1=1) :
    (∀ x ∈ Icc (-1:ℝ) 1, y x=x/(κ*α*Real.sqrt (α+γ*x^2))) ∧ (κ*α)^2*(α+γ)=1 := by
  let F := fun t : ℝ => t/(κ*α*Real.sqrt (α+γ*t^2))
  have hd (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) := quadratic_volume_primitive α γ κ x ha hk (normpos x hx)
  have d0 (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : HasDerivAt (fun t => y t-F t) 0 x := by
    simpa only [sub_self] using (volume x hx).sub (hd x (Ioo_subset_Icc_self hx))
  obtain ⟨a,aconst⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (d0 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (d0 x hx).deriv)
  have inner : EqOn (fun t => y t-F t) (fun _ => a) (Ioo (-1:ℝ) 1) := fun x hx => aconst x hx
  have both := inner.of_subset_closure (ct.sub (fun x hx => (hd x hx).continuousAt.continuousWithinAt))
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)])
  have left := both (x := -1) (by constructor <;> norm_num)
  have right := both (x := 1) (by constructor <;> norm_num)
  simp only [F,south,north,neg_sq,one_pow,mul_one,neg_div] at left right
  have az : a=0 := by linarith only [left,right]
  have hz : κ*α*Real.sqrt (α+γ)≠0 := by
    have := normpos 1 (by constructor <;> norm_num)
    simp only [one_pow,mul_one] at this
    exact (mul_pos (mul_pos hk ha) (Real.sqrt_pos.mpr this)).ne'
  constructor
  · intro x hx
    exact sub_eq_zero.mp ((both hx).trans az)
  · rw [az] at right
    have denom : κ*α*Real.sqrt (α+γ)=1 := by simpa only [one_mul] using (eq_div_iff hz).mp (sub_eq_zero.mp right)
    have s := normpos 1 (by constructor <;> norm_num)
    simp only [one_pow,mul_one] at s
    calc
      (κ*α)^2*(α+γ) = (κ*α*Real.sqrt (α+γ))^2 := by rw [mul_pow (κ*α),Real.sq_sqrt s.le]
      _ = 1 := by rw [denom,one_pow]

/-- From the calibrated angular solution, the Cartesian quotient has
constant radial and axial scale on the physical half-plane. -/
theorem homogeneous_quotient_scales (α γ κ r z ρ R Z : ℝ)
    (ha : 0<α) (hk : 0<κ) (pr : 0≤r) (pR : 0≤R) (pρ : 0<ρ)
    (normρ : ρ^2=r^2+z^2) (positive : 0<α+γ*(z/ρ)^2)
    (polar : R^2+Z^2=ρ^2*(α+γ*(z/ρ)^2))
    (angular : Z/(ρ*Real.sqrt (α+γ*(z/ρ)^2))=(z/ρ)/(κ*α*Real.sqrt (α+γ*(z/ρ)^2)))
    (cal : (κ*α)^2*(α+γ)=1) : Z=z/(κ*α) ∧ R=Real.sqrt α*r := by
  have p := Real.sqrt_pos.mpr positive
  let t := Real.sqrt (α+γ*(z/ρ)^2)
  change Z/(ρ*t)=(z/ρ)/(κ*α*t) at angular
  have pt : t≠0 := p.ne'
  field_simp only [pt,pρ.ne',hk.ne',ha.ne',ne_eq] at angular
  have za : Z*(κ*α)=z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (ρ*t)*(Z*(κ*α)-z)=0 from by linear_combination angular)).resolve_left (mul_ne_zero pρ.ne' pt)
  have zz : Z^2=(α+γ)*z^2 := by
    rw [←za]
    linear_combination -Z^2*cal
  have rsq : R^2=α*r^2 := by
    rw [zz] at polar
    field_simp [pρ.ne'] at polar
    linear_combination polar + α*normρ
  refine ⟨(eq_div_iff (mul_pos hk ha).ne').mpr za,?_⟩
  have sq : R^2=(Real.sqrt α*r)^2 := by rw [mul_pow,Real.sq_sqrt ha.le,rsq]
  nlinarith only [sq,pR,mul_nonneg (Real.sqrt_nonneg α) pr]

end
end Ericksen.Plane
