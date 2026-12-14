import Ericksen.PolarPhysicalDivergenceJet
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Uniform Cartesian divergence remainder for every transverse director
on any separated signed height slab, using one relative cap for all labels. -/
def PoleSlabDivergence {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (i : Fin 3) : Prop :=
  ∀ m M : ℝ,0<m → m≤M → ∃ b C : ℝ,0≤C ∧ ∀ h : ℝ,0<Real.cos e*h → |h|∈Icc m M → ∀ p : P,p 0-Real.log |h|<b →
    ∀ j,j≠i → let f:=g.frame ![p 0,p 1,h];let x:=f.chart.base.coords
    |vectorDiv (poleDirector f j) x-dot (tubeRadialUnit (p 1)) (poleDirector f j x)/Real.exp (p 0)|≤C

/-- On any separated slab the quadratic angle estimate and the linear tilt
estimate yield div(e) = eᵣ/r + O(1) for both transverse actual local directors. -/
theorem pole_quantitative_slab_divergence {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (iso : PoleIsolatedLabel g e i s δ B) (rates : PoleQuantitativeAngles g e i) : PoleSlabDivergence g e i := by
  intro m M pm order
  obtain ⟨b,C,pc,both⟩:=rates
  obtain ⟨a,pa,floor⟩:=pole_relative_length_floor g pos inj H iso
  obtain ⟨T,pt,tilt⟩:=pole_relative_axial_tilt g pos inj H iso
  obtain ⟨K,pk,raw⟩:=pole_separated_director_rates g pos inj H m M pm order
  let t:=min (min s a) (min 1 ((min 1 m)/M))
  have pM:=pm.trans_le order
  have positive : 0<t := lt_min (lt_min iso.width pa) (lt_min zero_lt_one (div_pos (lt_min zero_lt_one pm) pM))
  let C' := (2*C+4*T*K)/m+K
  refine ⟨min b (Real.log t),C',by dsimp [C'];positivity,?_⟩
  intro h side slab p left j hj
  let r:=Real.exp (p 0)
  let ρ:=r/|h|
  have pr : 0<r:=Real.exp_pos _
  have nh := pm.trans_le slab.1
  have pρ : 0<ρ:=div_pos pr nh
  have rad : Real.exp (p 0-Real.log |h|)=ρ := by rw [Real.exp_sub,Real.exp_log nh]
  have st : ρ≤t := by rw [←rad];exact ((Real.lt_log_iff_exp_lt positive).mp (left.trans_le (min_le_right ..))).le
  have smallR : r≤min 1 m := calc
    r = ρ*|h| := (div_mul_cancel₀ r nh.ne').symm
    _ ≤ ρ*M := mul_le_mul_of_nonneg_left slab.2 pρ.le
    _ ≤ _ := (le_div_iff₀ pM).mp (st.trans ((min_le_right ..).trans (min_le_right ..)))
  let f:=g.frame ![p 0,p 1,h]
  let x:=f.chart.base.coords
  let A:=poleDirector f j
  let J:=fderiv ℝ A x
  obtain ⟨_,_,rate⟩:=both j hj
  have column : ‖fderiv ℝ (poleFixedAngle g h j) p‖≤C*ρ^2 := by
    have d:=(rate h side p (left.trans_le (min_le_left ..))).1
    simpa only [two_mul,Real.exp_add,rad,pow_two] using d
  have ax : |A x 2|≤T*ρ := tilt h side p (st.trans ((min_le_left ..).trans (min_le_left ..))) j hj
  have hf:=floor h side p (st.trans ((min_le_left ..).trans (min_le_right ..))) j hj
  have bounds:=raw h slab p smallR j 2
  have hor : r*(|J (basisVector 0) 2|+|J (basisVector 1) 2|)≤2*K := by rw [mul_add];linarith [bounds.1 0,bounds.1 1]
  have rem:=pole_divergence_at_mark g pos inj h j p hf
  let E:=|vectorDiv A x-dot (tubeRadialUnit (p 1)) (A x)/r|
  have one : ρ≤1 := st.trans ((min_le_right ..).trans (min_le_left ..))
  have reduced : r*E≤(2*C+4*T*K)*ρ+r*K := calc
    r*E ≤ _ := rem
    _ ≤ 2*(C*ρ)+2*(T*ρ)*(2*K)+r*K := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left bounds.2 pr.le)
      apply add_le_add (mul_le_mul_of_nonneg_left (column.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg pρ.le (sub_nonneg.mpr one)] : ρ^2≤ρ) pc)) (by norm_num))
      exact mul_le_mul (mul_le_mul_of_nonneg_left ax (by norm_num)) hor (by positivity) (by positivity)
    _ = _ := by ring
  have mρ : ρ≤r/m := div_le_div_of_nonneg_left pr.le pm slab.1
  apply (le_of_mul_le_mul_left (a:=r) · pr)
  exact reduced.trans ((add_le_add_right (mul_le_mul_of_nonneg_left mρ (by positivity : 0≤2*C+4*T*K)) _).trans_eq (by dsimp [C'];ring))

/-- The original phase bounds and isolated label provide the divergence
estimate on every separated slab at either genuine pole. -/
theorem pole_physical_slab_divergence {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) : PoleSlabDivergence g e i :=
  pole_quantitative_slab_divergence g pos inj H iso (pole_physical_quantitative_angles g pos inj H pole E iso)
end
end Ericksen.Plane.Dilation
