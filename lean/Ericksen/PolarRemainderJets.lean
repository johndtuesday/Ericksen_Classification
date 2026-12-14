import Ericksen.PolarAngleCap
import Ericksen.PolarHorizontalBlockBound
import Ericksen.PolarPressureInterpolation

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

private theorem partial_row_sum (u : Fin 3 → V → ℝ) {x : V}
    (du : ∀ b, DifferentiableAt ℝ (u b) x) (a : Fin 3) :
    partialD a (fun z => ∑ b,u b z) x = ∑ b,partialD a (u b) x := by
  simp [partialD,fderiv_sum (fun b _ => du b),ContinuousLinearMap.sum_apply]

/-- The fifteen Cartesian second derivatives used by the planar pressure
argument: both horizontal force components in both horizontal directions,
and the axial component in the axial direction, each summed over three columns. -/
def PolarRemainderJetBound (R : V → Mat) (x : V) (K : ℝ) : Prop :=
  ∀ a n : Fin 3, (a=2 ↔ n=2) → ∀ b : Fin 3, |partialD a (partialD b (fun z => R z n b)) x| ≤ K

/-- Differentiating the row divergence sums exactly three entries of the
Cartesian stress Hessian. The five selected row derivatives cost at most 3K each. -/
theorem polar_remainder_row_bound {R : V → Mat} {x : V} {K : ℝ}
    (reg : ∀ n b, ContDiffAt ℝ 2 (fun z => R z n b) x) (h : PolarRemainderJetBound R x K)
    (a n : Fin 3) (useRow : a=2 ↔ n=2) : |partialD a (fun y => divergence R y n) x| ≤ 3*K := by
  have db (b : Fin 3) : DifferentiableAt ℝ (partialD b (fun z => R z n b)) x :=
    (((reg n b).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have eq : partialD a (fun y => divergence R y n) x = ∑ b,partialD a (partialD b (fun z => R z n b)) x := by
    change partialD a (fun y => ∑ b,partialD b (fun z => R z n b) y) x = _
    exact partial_row_sum _ db a
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _b : Fin 3,K := Finset.sum_le_sum fun b _ => h a n useRow b
    _ = 3*K := by simp

/-- The axial force of the subtracted block vanishes identically, so the
full axial force and the residual axial force have identical derivatives. -/
theorem pole_axial_force_remainder {d} (f : BasedFrame d) (i j k : Fin 3) :
    (fun y => divergence (poleAngleRemainder f i j k) y 2) =
      fun y => divergence (poleInverseStress f) y 2 := by
  funext y
  simp [divergence,Fin.sum_univ_three,poleAngleRemainder,planarAngleStress,fderiv_sub_const]

/-- The fifteen stated entrywise bounds control the two omitted readings
of the actual physical germ, with the explicit constant 15K. -/
theorem polar_omitted_readings_of_jets {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i j k : Fin 3) {K : ℝ}
    (nz : 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords))
    (h : PolarRemainderJetBound (poleAngleRemainder f i j k) f.chart.base.coords K) :
    polarOmittedReadings f i j k ≤ 15*K := by
  let R := poleAngleRemainder f i j k
  let x := f.chart.base.coords
  have reg := pole_remainder_two pos inj f i j k nz
  have df : DifferentiableAt ℝ (planarForce R) x :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp x
      (((polar_row_regular reg 0).differentiableAt le_rfl).prodMk ((polar_row_regular reg 1).differentiableAt le_rfl))
  obtain ⟨hr,hi⟩ := pole_horizontal_readings df
  let F := divergence R
  change (poleHorizontalD (planarForce R) x).re = partialD 0 (fun y => F y 0) x + partialD 1 (fun y => F y 1) x at hr
  change (poleHorizontalD (planarForce R) x).im = partialD 0 (fun y => F y 1) x - partialD 1 (fun y => F y 0) x at hi
  have bound (a n) (u : a=2 ↔ n=2) : |partialD a (fun y => F y n) x| ≤ 3*K := polar_remainder_row_bound reg h a n u
  have val := Complex.norm_le_abs_re_add_abs_im (poleHorizontalD (planarForce R) x)
  rw [hr,hi] at val
  unfold polarOmittedReadings
  rw [←pole_axial_force_remainder f i j k]
  change |partialD 2 (fun y => F y 2) x| + ‖poleHorizontalD (planarForce R) x‖ ≤ 15*K
  linarith only [val,abs_add (partialD 0 (fun y => F y 0) x) (partialD 1 (fun y => F y 1) x),
    abs_sub (partialD 0 (fun y => F y 1) x) (partialD 1 (fun y => F y 0) x),
    bound 2 2 Iff.rfl,bound 0 0 Iff.rfl,bound 1 1 Iff.rfl,bound 0 1 (by decide),bound 1 0 (by decide)]

/-- The archived angle estimate follows on one subcap from a uniform bound
for the fifteen specified residual Hessian entries. No derivative of the
angle or pressure is an additional hypothesis here. -/
theorem pole_angle_cap_of_jets {d c q U spinRate S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B)
    (jets : ∃ u : ℝ, 0<u ∧ ∃ A : ℝ, 0≤A ∧ ∀ z : poleSide e, poleSideRadius z ≤ u →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j k, j≠i → k≠i → j≠k → PolarRemainderJetBound (poleAngleRemainder f i j k) f.chart.base.coords A) :
    ∃ t : ℝ, 0<t ∧ t≤s ∧ ∃ K : ℝ, 0≤K ∧ ∀ z : poleSide e, poleSideRadius z≤t →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j, j≠i → 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords) ∧
        ‖poleHorizontalD (poleHorizontalD (horizontalLineAngle (poleDirector f j))) f.chart.base.coords‖ ≤ K := by
  obtain ⟨u,pu,A,pA,rates⟩ := jets
  obtain ⟨v,pv,_,floor⟩ := pole_horizontal_length_floor pos inj g H L
  apply pole_angle_cap_of_remainders pos inj g H E L
  refine ⟨min u v,lt_min pu pv,15*A,by positivity,?_⟩
  intro z hz j k hj hk hjk
  have nz := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) (floor z (hz.trans (min_le_right ..)) j hj)
  exact polar_omitted_readings_of_jets pos inj _ i j k nz (rates z (hz.trans (min_le_left ..)) j k hj hk hjk)

end
end Ericksen.Plane.Dilation
