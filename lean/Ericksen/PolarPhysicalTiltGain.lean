import Ericksen.PolarFrozenResidual
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On a sufficiently narrow isolated cap the signed selected velocity reading
is bounded away from zero regardless of the orientation chosen on each chart. -/
theorem pole_signed_anchor_floor {d c q U spinRate S e s u δ B i} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (L : PoleIsolatedLabel g e i s δ B) (us : u≤s) (tiny : B*u≤1/12) (z : PoleSliceSite e u) :
    let x := poleSliceMark g z
    1/6 ≤ |dot (poleSliceDirector g z i x) (poleSliceVelocity g z x)| := by
  intro x
  let f := poleJetFrame g u z
  let v := (poleShellSpeeds g z.val.val).1
  have axis : 1/2≤|v 2| := by rw [show v 2=_ from (pole_shell_velocity_components g H _).1]; exact pole_half_cap_height _ (z.property.trans (us.trans L.small))
  obtain ⟨k,big⟩ := pole_velocity_large_reading (marked_director_grams f pos inj).1 v
  have ki : k=i := by
    by_contra ne
    have bd := L.readings z.val (z.property.trans us) k ne
    have ub := (mul_le_mul_of_nonneg_left z.property L.bound).trans tiny
    change |v 2|≤3*|dot v (materialColumns f f.point k)| at big
    change |dot v (materialColumns f f.point k)|≤B*poleSideRadius z.val at bd
    linarith only [axis,big,bd,ub]
  subst k
  have mark : poleSliceVelocity g z x=v := by
    simp only [x,poleSliceVelocity,pole_freeze_fix,poleShellSpeeds,v];rw [show poleSliceMark g z=tubeLogPosition (poleUnitLabel z.val.val) from g.mark _]
  rw [mark,poleSliceDirector,pole_freeze_fix]
  change 1/6 ≤ |dotProduct (materialColumns f f.point i) v|
  rw [dotProduct_comm]
  change 1/6 ≤ |dot v (materialColumns f f.point i)|
  change |v 2|≤3*|dot v (materialColumns f f.point i)| at big
  linarith only [axis,big]

/-- On an isolated cap with a separated selected reading, order-one phase
two-jets force order-one two-jets of both signed horizontal tilt components
on the actual Cartesian slice. -/
theorem pole_frozen_selected_orders {d c q U spinRate S e s u δ B i} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (L : PoleIsolatedLabel g e i s δ B)
    (us : u≤s) (tiny : B*u≤1/12)
    (phase : ∀ a : Fin 2,PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 1
      (fun z => poleShellHorizontalComponent g z.val.val a ∘ poleDropHeight)) :
    ∀ a : Fin 2,PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 1
      (fun z y => poleSliceDirector g z i y a.castSucc) := by
  let v := @poleSliceVelocity _ _ _ _ _ _ e u g
  let P := fun (j : Fin 3) (z : PoleSliceSite e u) y => poleSliceProjector g z j y
  let A := fun (z : PoleSliceSite e u) y => poleSliceDirector g z i y
  let r := fun z : PoleSliceSite e u => poleSideRadius z.val
  let x := @poleSliceMark _ _ _ _ _ _ e u g
  have thin := us.trans L.small
  obtain ⟨dirs,proj,_⟩ := pole_frozen_strain_orders (e:=e) g pos inj H thin
  obtain ⟨hor,vel⟩ := pole_slice_velocity_orders (e:=e) (u:=u) g H
  have res := pole_slice_residual_orders g pos inj H thin phase
  have ratio := (pole_slice_energy_orders (e:=e) g pos inj H thin).2
  have anc : PoleJetOrder r x 0 (fun z y => dot (A z y) (v z y)) :=
    pole_order_sum Finset.univ _ (fun a _ => pole_order_mul (dirs i a) (vel a))
  intro a
  refine pole_selected_director_order (i:=i) (P:=fun j z y => (P j z y).mulVec (v z y) a.castSucc)
    (hor a) ?_ anc (by norm_num : (0:ℝ)<1/6) (pole_signed_anchor_floor pos inj g H L us tiny) ?_
  · intro j ne
    refine pole_complement_projected_orders (d j) (proj j) res ratio L.gap ?_ ?_ a.castSucc
    · intro z;rw [(pole_slice_mark_readings g H z).1];exact (L.labels z.val (z.property.trans us)).2 j ne
    · intro z;filter_upwards [pole_freeze_eventually (pole_material_spectral_germ (poleJetFrame g u z) pos inj)] with y sp
      exact pole_projected_residual_eq _ _ _ _ _ (sp.2.2 j (v z y)).1
  · intro z
    filter_upwards [pole_freeze_eventually (pole_material_spectral_germ (poleJetFrame g u z) pos inj),
      pole_freeze_eventually (pole_director_germ pos inj (poleJetFrame g u z))] with y sp dy
    refine ⟨by simpa only [Finset.sum_apply] using congrFun (sp.1 (v z y)) a.castSucc,?_⟩
    change (materialProjectorStress _ _ i _).mulVec _ a.castSucc = A z y a.castSucc*dot (A z y) (v z y)
    rw [dy.2 i]
    simp only [mulVec,vecMulVec,dot,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;change A z y a.castSucc * A z y j * v z y j=A z y a.castSucc*(A z y j * v z y j);ring

/-- At an actual pole the six sharper Cartesian Hessian estimates for the
aligned signed director follow from the physical assumptions. The constants
are uniform over all lifted longitudes and both signs of the director. -/
theorem pole_physical_tilt_gain {d c q U spinRate S e s δ B i} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B) : PoleHorizontalTiltHessian g e i := by
  obtain ⟨η,pη,phase⟩ := pole_frozen_phase_orders g pole E.scaled
  let u := min s (min η (1/(12*(B+1))))
  have den : 0<12*(B+1) := by linarith only [L.bound]
  have pu : 0<u := lt_min L.width (lt_min pη (one_div_pos.mpr den))
  have tiny : u≤1/(12*(B+1)) := (min_le_right ..).trans (min_le_right ..)
  have narrow : B*u≤1/12 := by nlinarith only [(le_div_iff₀ den).mp tiny,pu]
  have tilt := pole_frozen_selected_orders pos inj g H L (min_le_left s _) narrow
    (phase u ((min_le_right ..).trans (min_le_left ..)))
  choose C _ bd using tilt
  obtain ⟨K,pK,major⟩ := pole_finite_majorant C
  refine ⟨u,pu,K,pK,?_⟩
  intro z sm f v a b _
  let t : PoleSliceSite e u := ⟨z,sm⟩
  let r := poleSideRadius z
  let x := poleSliceMark g t
  let F := fun y => poleDirector f i y v.castSucc
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have reg : ContDiffAt ℝ 2 F (poleFreeze (x 2) x) := by rw [pole_freeze_fix];exact contDiffAt_pi.mp (pole_director_two pos inj f i) v.castSucc
  have raw := bd v t
  change PoleScalarJet r x (F ∘ poleFreeze (x 2)) (C v*r^1) at raw
  have h := raw.2.2.2 a.castSucc b.castSucc
  have step (j : Fin 2) : poleStep r j.castSucc=r := by fin_cases j <;> rfl
  have ne (j : Fin 2) : j.castSucc ≠ (2:Fin 3) := by fin_cases j <;> decide
  rw [pole_scaled_second raw.1,step,step,pole_freeze_second _ reg,if_neg (not_or.mpr ⟨ne a,ne b⟩),
    pole_freeze_fix,abs_mul,abs_of_nonneg (mul_nonneg pr.le pr.le),mul_assoc,pow_one,mul_comm (C v)] at h
  exact (le_of_mul_le_mul_left h pr).trans (major v)
end
end Ericksen.Plane.Dilation
