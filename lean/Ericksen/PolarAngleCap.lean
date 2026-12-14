import Ericksen.PolarStressRemainder

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- The two omitted readings in the three-dimensional pressure calculation:
the axial derivative of the axial force and the horizontal complex derivative
of the residual force. Both are computed from the given physical stress. -/
def polarOmittedReadings {d} (f : BasedFrame d) (i j k : Fin 3) : ℝ :=
  let x := f.chart.base.coords
  |partialD 2 (fun y => divergence (poleInverseStress f) y 2) x| +
    ‖poleHorizontalD (planarForce (poleAngleRemainder f i j k)) x‖

/-- The exact physical identity bounds the twice differentiated line angle
by the double divergence and the two omitted readings divided by the transverse gap. -/
theorem pole_angle_estimate_at_mark {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) (jk : j ≠ k)
    (nz : 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords)) :
    let x := f.chart.base.coords
    let E := horizontalLineAngle (poleDirector f j)
    ‖poleHorizontalD (poleHorizontalD E) x‖ ≤
      (|vectorDiv (divergence (poleInverseStress f)) x| + polarOmittedReadings f i j k) /
        |((d j)⁻¹-(d k)⁻¹)/2| := by
  intro x E
  let q := ((d j)⁻¹-(d k)⁻¹)/2
  have gap : 0 < |q| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (inv_injective.ne (inj.ne jk))) (by norm_num))
  apply (le_div_iff₀ gap).mpr
  rw [mul_comm]
  have eq := pole_physical_second_identity pos inj f i j k nz
  have lhs : |q| *‖poleHorizontalD (poleHorizontalD E) x‖ =
      ‖(q:ℂ)*poleHorizontalD (poleHorizontalD E) x‖ := by simp [Complex.norm_real]
  rw [lhs,eq]
  apply (norm_sub_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs,polarOmittedReadings,←add_assoc]
  exact add_le_add_right (abs_sub _ _) _

/-- At fixed spectrum, a uniform bound for the two explicit physical
remainder readings suffices for the §I.7.2 angle estimate. One cap and
one constant work for both transverse labels and all lifted angular marks. -/
theorem pole_angle_cap_of_remainders {d c q U spinRate S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B)
    (rem : ∃ u : ℝ, 0<u ∧ ∃ A : ℝ, 0≤A ∧ ∀ z : poleSide e, poleSideRadius z ≤ u →
      ∀ j k, j≠i → k≠i → j≠k → polarOmittedReadings (g.frame (poleUnitLabel z.val)) i j k ≤ A) :
    ∃ t : ℝ, 0<t ∧ t≤s ∧ ∃ K : ℝ, 0≤K ∧ ∀ z : poleSide e, poleSideRadius z≤t →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j, j≠i → 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords) ∧
        ‖poleHorizontalD (poleHorizontalD (horizontalLineAngle (poleDirector f j))) f.chart.base.coords‖ ≤ K := by
  obtain ⟨u,pu,A,pA,hA⟩ := rem
  obtain ⟨v,pv,vs,floor⟩ := pole_horizontal_length_floor pos inj g H L
  obtain ⟨w,pw,_,C,pC,src⟩ := pole_uniform_double_divergence pos inj g H E L
  let G := fun j k => |((d j)⁻¹-(d k)⁻¹)/2|⁻¹
  let K := (C+A)*(∑ j,∑ k,G j k)
  have pp (j k) : 0 ≤ G j k := inv_nonneg.mpr (abs_nonneg _)
  refine ⟨min v (min w u),lt_min pv (lt_min pw pu),(min_le_left ..).trans vs,K,
    mul_nonneg (add_nonneg pC pA) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => pp j k),?_⟩
  intro z hz f j hj
  obtain ⟨k,hk,hjk⟩ : ∃ k : Fin 3,k≠i ∧ j≠k := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have fl := floor z (hz.trans (min_le_left ..)) j hj
  have pn : 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords) := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) fl
  refine ⟨pn,(pole_angle_estimate_at_mark pos inj f i j k hjk pn).trans ?_⟩
  have a := hA z ((hz.trans (min_le_right ..)).trans (min_le_right ..)) j k hj hk hjk
  have b := (src z ((hz.trans (min_le_right ..)).trans (min_le_left ..))).1
  have jbound (m) : G m k ≤ ∑ n,G m n := Finset.single_le_sum (fun n _ => pp m n) (Finset.mem_univ k)
  have all : G j k ≤ ∑ m,∑ n,G m n := (jbound j).trans
    (Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun n _ => pp m n) (Finset.mem_univ j))
  rw [div_eq_mul_inv]
  exact mul_le_mul (add_le_add b a) all (pp j k) (add_nonneg pC pA)

end
end Ericksen.Plane.Dilation
