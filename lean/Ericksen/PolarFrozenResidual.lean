import Ericksen.PolarFrozenStrain
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
variable {d c q U spinRate S e u}
variable (g : DevelopedPolarFamily d c q U spinRate S)

/-- The actual target speed squared on the slice, evaluated through the physical Gram matrix. -/
def poleSliceEnergy (z : PoleSliceSite e u) (y : V) :=
  let v := poleSliceVelocity g z y
  dot v ((poleSliceGram g z y).mulVec v)

/-- The Rayleigh quotient of the physical strain in the common velocity direction. -/
def poleSliceRatio (z : PoleSliceSite e u) (y : V) :=
  poleSliceEnergy g z y / dot (poleSliceVelocity g z y) (poleSliceVelocity g z y)

/-- The full velocity residual of the physical strain on a constant-height slice. -/
def poleSliceResidual (z : PoleSliceSite e u) (y : V) :=
  (poleSliceGram g z y).mulVec (poleSliceVelocity g z y) - poleSliceRatio g z y • poleSliceVelocity g z y

/-- At the mark the frozen quotient equals the observed two-body speed ratio,
and the axial velocity equals the signed height everywhere on its slice. -/
theorem pole_slice_mark_readings (H : PoleMatchedDevelopment g) (z : PoleSliceSite e u) :
    poleSliceRatio g z (poleSliceMark g z)=poleShellRatio g z.val.val ∧
    ∀ y,poleSliceVelocity g z y 2=Real.cos z.val.val.val.1 := by
  let p : PoleTestSite e u := (z,0)
  have hm : poleTestLine p 0=poleSliceMark g z := by simp [poleTestLine,p,poleSliceMark,poleJetFrame,g.mark]
  have eq := pole_line_ratio_at_mark g H p
  simp only [poleLineRatio,poleLineTargetEnergy,poleLineSourceEnergy,poleLineVelocity,poleLineGram,hm] at eq
  constructor
  · simpa only [poleSliceRatio,poleSliceEnergy,poleSliceGram,poleSliceVelocity,pole_freeze_fix] using eq
  · intro y;rw [poleSliceVelocity,pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)]
    simp only [Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero]
    simp [poleFreeze,sliceMap]
    rw [show poleSliceMark g z=tubeLogPosition (poleUnitLabel z.val.val) from g.mark _];rfl

/-- The physical energy and Rayleigh quotient have order-zero two-jets on a
half-cap. The source speed has a fixed positive lower bound there. -/
theorem pole_slice_energy_orders (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (H : PoleMatchedDevelopment g) (thin : u≤1/2) :
    let O := PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 0
    O (poleSliceEnergy g) ∧ O (poleSliceRatio g) := by
  intro O
  let v := @poleSliceVelocity _ _ _ _ _ _ e u g
  have vel := (pole_slice_velocity_orders (e:=e) (u:=u) g H).2
  have mat := (pole_frozen_strain_orders (e:=e) g pos inj H thin).2.2
  have col (a : Fin 3) : O (fun z y => (poleSliceGram g z y).mulVec (v z y) a) :=
    pole_order_sum Finset.univ _ (fun j _ => pole_order_mul (mat a j) (vel j))
  have tgt : O (poleSliceEnergy g) := pole_order_sum Finset.univ _ (fun a _ => pole_order_mul (vel a) (col a))
  have src : O (fun z y => dot (v z y) (v z y)) := pole_order_sum Finset.univ _ (fun a _ => pole_order_mul (vel a) (vel a))
  refine ⟨tgt,pole_order_div_gap tgt src (by norm_num : (0:ℝ)<1/4) ?_⟩
  intro z
  let b := v z (poleSliceMark g z)
  have height : 1/2≤|b 2| := by rw [show b 2=_ from (pole_slice_mark_readings g H z).2 _];exact pole_half_cap_height _ (z.property.trans thin)
  apply le_trans _ (le_abs_self _)
  change 1/4≤dotProduct b b
  rw [dotProduct,Fin.sum_univ_three]
  nlinarith only [(sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _)).mpr height,sq_abs (b 2),sq_nonneg (b 0),sq_nonneg (b 1)]

/-- The physical phase bound transfers to all three components of the
energy-weighted strain residual on the same half-cap, including their Hessians. -/
theorem pole_slice_residual_orders (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (H : PoleMatchedDevelopment g) (thin : u≤1/2)
    (phase : ∀ v : Fin 2,PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 1
      (fun z => poleShellHorizontalComponent g z.val.val v ∘ poleDropHeight)) :
    ∀ a,PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 1
      (fun z y => poleSliceResidual g z y a) := by
  let v := @poleSliceVelocity _ _ _ _ _ _ e u g
  have vel := (pole_slice_velocity_orders (e:=e) (u:=u) g H).2
  have energy := (pole_slice_energy_orders (e:=e) g pos inj H thin).1
  have height (z : PoleSliceSite e u) (y) : 1/2≤|v z y 2| := by
    rw [show v z y 2=_ from (pole_slice_mark_readings g H z).2 _];exact pole_half_cap_height _ (z.property.trans thin)
  refine pole_full_residual_orders (v:=v) vel ?_ (by norm_num : (0:ℝ)<1/2) (fun z => height z _) ?_
  · intro a;apply pole_order_congr (pole_order_mul energy (phase a));intro z
    let f := poleJetFrame g u z
    have law := developed_frame_match g H.source H.target H.ort H.det H.spin H.physical (poleUnitLabel z.val.val)
    have mh : poleSliceMark g z 2=Real.cos z.val.val.val.1 := by rw [show poleSliceMark g z=tubeLogPosition (poleUnitLabel z.val.val) from g.mark _];rfl
    filter_upwards [pole_freeze_eventually law,pole_freeze_eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with y push mem
    have eq := pole_metric_phase_residual (placed f.chart) _ _ _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds mem)).differentiableAt (by simp)) push a
    change poleSliceEnergy g z y * poleShellHorizontalComponent g z.val.val a (poleDropHeight y) = _
    unfold poleShellHorizontalComponent poleHorizontalPhase
    rw [←mh]
    exact eq.symm
  · intro z;apply Eventually.of_forall;intro y
    have nv : v z y≠0 := fun eq => (abs_pos.mp ((by norm_num : (0:ℝ)<1/2).trans_le (height z y))) (congrFun eq 2)
    exact pole_gram_residual_horizontal _ _ nv
end
end Ericksen.Plane.Dilation
