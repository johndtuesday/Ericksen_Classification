import Ericksen.PitchedPressureVariations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
open scoped ContDiff

/-- The characteristic polynomial of the physical normalized placement
strain is constant as a Cartesian germ in every fixed orthonormal ruler. -/
theorem normalized_placement_spectral_germ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {r : ℝ} (pr : 0<r) (D : Mat) (ort : gram D (fun _=>1)) (μ : ℝ) :
    (fun z=>((show Mat from placementStrain (cartesianPlacement f r D) z)-μ • (1:Mat)).det) =ᶠ[𝓝 (0:V)] fun _=>∏ i,(d i-μ) := by
  let P := cartesianPlacement f r D
  let M := (inMaterialRuler D ∘ radiusRulers f r) ∘ P
  have near := (cartesian_placement_smooth f r D).continuousAt.tendsto
  rw [cartesian_placement_zero] at near
  filter_upwards [actual_material_coordinates f pr pos inj D ort,near.eventually (actual_director_law f pr pos inj D ort)] with z hz hM
  dsimp only
  rw [hz.2.2]
  exact frame_pencil_det (Matrix.transpose (M z).2) d (by simpa only [transpose_transpose] using (gram_unit_matrix _).mp hM.metric) μ

/-- Lift a scalar test by either retaining its value or taking one ordered
Cartesian derivative. -/
def scalarJetStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Option (Fin 3)) (F : E → ℝ) (j : MaterialJet E) : ℝ :=
  match a with | none => F j.1 | some i => jetPartial F i j

/-- Lifting an analytic scalar test preserves analyticity. -/
theorem scalar_jet_step_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Option (Fin 3)) (F : E → ℝ) (j : MaterialJet E) (af : AnalyticAt ℝ F j.1) :
    AnalyticAt ℝ (scalarJetStep a F) j := by
  cases a with
  | none => exact af.comp analyticAt_fst
  | some i => exact jet_partial_analytic _ i af

/-- A constant germ retains its constant in the value slot and vanishes
in each derivative slot of the physical jet. -/
theorem constant_jet_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Option (Fin 3))
    (F : E → ℝ) (C : V → E) (c : ℝ) (af : ∀ j,AnalyticAt ℝ F j)
    (sm : ∀ᶠ z in 𝓝 (0:V),DifferentiableAt ℝ C z) (eq : F ∘ C =ᶠ[𝓝 (0:V)] fun _=>c) :
    scalarJetStep a F ∘ extendJet (fun i _=>basisVector i) C =ᶠ[𝓝 (0:V)] fun _=>a.elim c (fun _=>0) := by
  cases a with
  | none => exact eq
  | some i =>
    filter_upwards [sm,eq.fderiv (𝕜:=ℝ)] with z hz same
    change jetPartial F i _=0
    rw [jet_partial_chain F C i (af _).differentiableAt hz,same,fderiv_const]; rfl

/-- All fixed-spectrum tests through third spatial order, with arbitrary
ordered slots and arbitrary characteristic parameter. -/
def screwPencilTest (μ : ℝ) (a b c : Option (Fin 3)) : StrainThree → ℝ :=
  scalarJetStep c (scalarJetStep b (scalarJetStep a (fun T : RulerColumns=>((show Mat from T)-μ • (1:Mat)).det)))

/-- Every characteristic-polynomial jet test is analytic in the Cartesian jet. -/
theorem screw_pencil_test_analytic (μ : ℝ) (a b c : Option (Fin 3)) (j : StrainThree) :
    AnalyticAt ℝ (screwPencilTest μ a b c) j := by
  iterate 3 apply scalar_jet_step_analytic
  apply det_analytic_of_entries; intro i k
  exact (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
    ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _)).sub analyticAt_const

/-- At every actual pitched mark the characteristic polynomial has the
prescribed constant value and all ordered Cartesian derivatives through
order three vanish, including under repeated directions. -/
theorem actual_pitched_pencil_rows {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (μ : ℝ) (a b c : Option (Fin 3)) :
    screwPencilTest μ a b c (screwCartesianJet d G 1 x)=
      c.elim (b.elim (a.elim (∏ i,(d i-μ)) (fun _=>0)) (fun _=>0)) (fun _=>0) := by
  obtain ⟨f,s,t,q,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let C := placementStrain (cartesianPlacement f r D)
  let F := fun T : RulerColumns=>((show Mat from T)-μ • (1:Mat)).det
  let e := fun (i : Fin 3) (_ : V)=>basisVector i
  have ort := (gram_unit_matrix _).mpr (physical_screw_basis_proper s ss axis pr rad).1
  have af (j) : AnalyticAt ℝ F j := by
    apply det_analytic_of_entries; intro i k
    exact (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
      ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).analyticAt _)).sub analyticAt_const
  have sm := normalized_gram_smooth f pr.ne' D
  have sm1 := sm.mono fun _ h=>physical_extend_smooth h
  have sm2 := sm1.mono fun _ h=>physical_extend_smooth h
  have one := constant_jet_step a F C _ af (sm.mono fun _ h=>h.differentiableAt (by simp)) (normalized_placement_spectral_germ f pos inj pr D ort μ)
  have two := constant_jet_step b _ (extendJet e C) _ (fun j=>scalar_jet_step_analytic a F j (af _))
    (sm1.mono fun _ h=>h.differentiableAt (by simp)) one
  have three := constant_jet_step c _ (extendJet e (extendJet e C)) _ (fun j=>scalar_jet_step_analytic b _ j
    (scalar_jet_step_analytic a _ _ (af _))) (sm2.mono fun _ h=>h.differentiableAt (by simp)) two
  rw [pitched_placement_third_jet f pos inj s t ss push axis pr rad]; exact three.self_of_nhds

/-- The differential of each ordered spectral test annihilates the
pitched tangent jet at a pure mark, with no assumption on either pitch variation. -/
theorem pitched_pencil_first_variation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} (v : AugmentedIndex → ℝ) (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v))
    (μ : ℝ) (a b c : Option (Fin 3)) :
    let o := pureCoreInclusion v
    let J := screwCartesianJet d G 1
    fderiv ℝ (screwPencilTest μ a b c) (J o) (fderiv ℝ J o u.val)=0 := by
  intro o J
  have reg : AnalyticAt ℝ J o := analyticAt_fst.comp (pitched_jet_reading_analytic d G o)
  have p := screw_pencil_test_analytic μ a b c (J o)
  have eq := scalar_tangent_identity u.property (p.comp (f:=J) (x:=o) reg) analyticAt_const
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_pitched_pencil_rows pos inj hx μ a b c)
  rw [fderiv_comp o p.differentiableAt reg.differentiableAt,fderiv_const] at eq; exact eq

end
end Ericksen.Plane.CylinderModes
