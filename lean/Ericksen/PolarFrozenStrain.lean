import Ericksen.PolarFrozenPhaseOrders
import Ericksen.PolarSpectralGapJets
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Freezing at the height of a point fixes that point. -/
theorem pole_freeze_fix (x : V) : poleFreeze (x 2) x=x := by
  ext a;fin_cases a <;> simp [poleFreeze,poleDropHeight,sliceMap]

/-- The index of a physical mark retains its full unwrapped longitude. -/
abbrev PoleSliceSite (e u : ℝ) := {z : poleSide e // poleSideRadius z≤u}

variable {d c q U spinRate S e u}
variable (g : DevelopedPolarFamily d c q U spinRate S)

/-- The center in the physical source of a frozen unit-shell slice. -/
def poleSliceMark (z : PoleSliceSite e u) := (poleJetFrame g u z).chart.base.coords

/-- The material director on the physical plane of a marked chart. -/
def poleSliceDirector (z : PoleSliceSite e u) (j : Fin 3) (y : V) :=
  poleDirector (poleJetFrame g u z) j (poleFreeze (poleSliceMark g z 2) y)

/-- The actual material projector on the same physical plane. -/
def poleSliceProjector (z : PoleSliceSite e u) (j : Fin 3) (y : V) :=
  materialProjectorStress d (placed (poleJetFrame g u z).chart) j (poleFreeze (poleSliceMark g z 2) y)

/-- The actual strain on that plane, computed from the placement. -/
def poleSliceGram (z : PoleSliceSite e u) (y : V) :=
  pullMetric (placed (poleJetFrame g u z).chart) (poleFreeze (poleSliceMark g z 2) y)

/-- The common similarity velocity restricted to the physical horizontal plane. -/
def poleSliceVelocity (z : PoleSliceSite e u) (y : V) :=
  (polarRulerGenerator c.material U).field (poleFreeze (poleSliceMark g z 2) y)

/-- A germ in the source coordinates pulls back to the plane through its mark. -/
theorem pole_freeze_eventually {x : V} {P : V → Prop} (h : ∀ᶠ y in 𝓝 x,P y) :
    ∀ᶠ y in 𝓝 x,P (poleFreeze (x 2) y) := by
  have ct : Continuous (poleFreeze (x 2)) := continuous_const.add (sliceMap.comp poleDropHeight).continuous
  exact ct.continuousAt.tendsto.eventually ((pole_freeze_fix x).symm ▸ h)

/-- Raw order-zero two-jets of all signed directors, projectors, and strain
entries on the same frozen plane follow from physical matching and simple spectrum. -/
theorem pole_frozen_strain_orders (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (H : PoleMatchedDevelopment g) (thin : u≤1/2) :
    let O := PoleJetOrder (fun z : PoleSliceSite e u => poleSideRadius z.val) (poleSliceMark g) 0
    (∀ j a,O (fun z y => poleSliceDirector g z j y a)) ∧
    (∀ j a b,O (fun z y => poleSliceProjector g z j y a b)) ∧
    ∀ a b,O (fun z y => poleSliceGram g z y a b) := by
  intro O
  obtain ⟨A,pA,raw⟩ := pole_raw_two_jets (e:=e) pos inj g H
  have dirs (j a : Fin 3) : O (fun z y => poleSliceDirector g z j y a) := by
    refine ⟨A,pA,fun z => ?_⟩
    simpa only [pow_zero,mul_one] using pole_freeze_jet (raw z.val (z.property.trans thin) j a)
  have proj (j a b : Fin 3) : O (fun z y => poleSliceProjector g z j y a b) := by
    apply pole_order_congr (pole_order_mul (dirs j a) (dirs j b))
    intro z
    filter_upwards [pole_freeze_eventually (pole_director_germ pos inj (poleJetFrame g u z))] with y gr
    exact (congrArg (fun M : Mat => M a b) (gr.2 j)).symm
  refine ⟨dirs,proj,?_⟩
  intro a b
  have sum := pole_order_sum Finset.univ (fun j z y => d j*poleSliceProjector g z j y a b)
    (fun j _ => pole_order_scale (proj j a b) (d j))
  apply pole_order_congr sum
  intro z
  filter_upwards [pole_freeze_eventually (pole_material_spectral_germ (poleJetFrame g u z) pos inj)] with y sp
  exact (sp.2.1 a b).symm

/-- At the marked slice the two horizontal coordinates are O(r) through
two frozen derivatives; the constant signed height has order zero. -/
theorem pole_slice_velocity_orders (H : PoleMatchedDevelopment g) :
    let r := fun z : PoleSliceSite e u => poleSideRadius z.val
    let x := @poleSliceMark _ _ _ _ _ _ e u g
    (∀ a : Fin 2,PoleJetOrder r x 1 (fun z y => poleSliceVelocity g z y a.castSucc)) ∧
      ∀ a,PoleJetOrder r x 0 (fun z y => poleSliceVelocity g z y a) := by
  intro r x
  have pr (z : PoleSliceSite e u) : 0<r z := Real.sin_pos_of_pos_of_lt_pi z.val.val.property.1.1 z.val.val.property.1.2
  have mark (z : PoleSliceSite e u) : x z=cyl (r z) z.val.val.val.2 (Real.cos z.val.val.val.1) := by
    rw [show x z=tubeLogPosition (poleUnitLabel z.val.val) from g.mark _]
    change cyl (Real.exp (Real.log (r z))) _ _=_
    rw [Real.exp_log (pr z)]; rfl
  have coord (a : Fin 2) : PoleJetOrder r x 1 (fun _ y => y a.castSucc) := by
    refine ⟨1,zero_le_one,?_⟩;intro z
    let L : V →L[ℝ] ℝ := ContinuousLinearMap.proj a.castSucc
    have val : |L (x z)|≤r z := by
      rw [mark];fin_cases a <;> simp [L,cyl,abs_mul,abs_of_pos (pr z)] <;>
        apply mul_le_of_le_one_right (pr z).le <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
    have der (b : Fin 3) : poleJetD (r z) b L = fun _ => poleStep (r z) b * L (basisVector b) := by
      funext y;rw [poleJetD,partialD,L.hasFDerivAt.fderiv]
    simp only [pow_one,one_mul]
    refine ⟨L.contDiff.contDiffAt,val,?_,?_⟩
    · intro b;change |poleJetD (r z) b L _|≤_;rw [der]
      fin_cases a <;> fin_cases b <;> simp [L,poleStep,basisVector,abs_of_pos (pr z),(pr z).le]
    · intro a b;change |poleJetD (r z) a (poleJetD (r z) b L) _|≤_;rw [der];simp [poleJetD,partialD,(pr z).le]
  have vf (z : PoleSliceSite e u) (y : V) : poleSliceVelocity g z y=![y 0-spinRate*y 1,y 1+spinRate*y 0,x z 2] := by
    rw [poleSliceVelocity,pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)]
    ext a;fin_cases a <;> simp [poleFreeze,poleDropHeight,sliceMap,x]
  have hor (a : Fin 2) : PoleJetOrder r x 1 (fun z y => poleSliceVelocity g z y a.castSucc) := by
    fin_cases a
    · exact pole_order_congr (pole_order_sub (coord 0) (pole_order_scale (coord 1) spinRate)) fun z =>
        Eventually.of_forall fun y => (congrFun (vf z y) 0).symm
    · exact pole_order_congr (pole_order_add (coord 1) (pole_order_scale (coord 0) spinRate)) fun z =>
        Eventually.of_forall fun y => (congrFun (vf z y) 1).symm
  refine ⟨hor,?_⟩;intro a
  refine Fin.lastCases (motive:=fun j => PoleJetOrder r x 0 (fun z y => poleSliceVelocity g z y j)) ?_
    (fun b => pole_order_lower (hor b) (by decide) (fun z => (pr z).le) (fun _ => Real.sin_le_one _)) a
  have hz (z : PoleSliceSite e u) : |x z 2|≤1 := by rw [mark];exact Real.abs_cos_le_one _
  exact pole_order_congr (pole_order_coeff r x (fun z => x z 2) zero_le_one hz) fun z =>
    Eventually.of_forall fun y => (congrFun (vf z y) 2).symm
end
end Ericksen.Plane.Dilation
