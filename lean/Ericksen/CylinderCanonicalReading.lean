import Ericksen.CylinderStrainJetTransport
import Ericksen.CylinderModalTensorJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- The five actual scalar observables at a normalized state. The second and
fifth are axial and radial derivatives, respectively, of measured strain entries. -/
def observation (d : V) (G : ℝ) (i : Fin 5) : (AugmentedIndex → ℝ) → ℝ :=
  ![stateStrain d G 1 1,stateJet d G (stateStrain d G 1 1) [1],stateStrain d G 1 2,
    stateStrain d G 0 2,stateJet d G (stateStrain d G 0 2) [0]] i

/-- The observed first-jet map has globally analytic components on the ambient space. -/
theorem observation_analytic (d : V) (G : ℝ) (i : Fin 5) (x) :
    AnalyticAt ℝ (observation d G i) x := by
  fin_cases i <;> first
    | exact scalar_poly_analytic _ x
    | exact state_jet_analytic d G (scalar_poly_analytic _ x) [1]
    | exact state_jet_analytic d G (scalar_poly_analytic _ x) [0]

/-- Measure all five strain variations on the ideal tangent at a specified point. -/
def observedDifferential (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ) :
    idealTangent (actualLocus d G H k l) p →ₗ[ℝ] Modes :=
  LinearMap.pi fun i => (fderiv ℝ (observation d G i) p).toLinearMap.comp (idealTangent _ p).subtype

/-- The candidate physical reading is specified without a basis or a choice of
mode representatives. Its ingredients are the actual tensor and its derivatives. -/
def canonicalReading (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ) (α β δ shear K : ℝ) :
    idealTangent (actualLocus d G H k l) p →ₗ[ℝ] Modes :=
  (decode α β δ shear K).comp (observedDifferential d G H k l p)

/-- The canonical reading loses exactly the ideal-tangent directions invisible
to all five tensor differentials. -/
theorem canonical_injective_iff (d : V) (G H k l : ℝ) (p : AugmentedIndex → ℝ)
    (α β δ shear K : ℝ) (ang : β≠0) (ax : δ≠0) :
    Function.Injective (canonicalReading d G H k l p α β δ shear K) ↔
    ∀ u : idealTangent (actualLocus d G H k l) p,
      (∀ i,fderiv ℝ (observation d G i) p u.val=0) → u=0 := by
  let read := canonicalReading d G H k l p α β δ shear K
  let obs := observedDifferential d G H k l p
  constructor
  · intro faithful u flat
    apply faithful
    rw [map_zero]
    have zero : obs u=0 := funext flat
    change decode α β δ shear K (obs u)=0
    rw [zero,map_zero]
  · intro detect u v same
    apply sub_eq_zero.mp
    apply detect
    have eq := congrArg (encode α β δ shear K) same
    change encode α β δ shear K (decode α β δ shear K (obs u))=
      encode α β δ shear K (decode α β δ shear K (obs v)) at eq
    rw [encode_decode ang ax,encode_decode ang ax] at eq
    intro i; change fderiv ℝ (observation d G i) p (u.val-v.val)=0
    rw [map_sub]; exact sub_eq_zero.mpr (congrFun eq i)

/-- The four remaining radial response differentials. The fourth observation
already differentiates to the fifth by definition. Constants do not affect this test. -/
def radialResidual (d : V) (G K : ℝ) (j : Fin 4) : (AugmentedIndex → ℝ) → ℝ :=
  let O := observation d G
  let D := fun i => lieReading (O i) (stateField d G 0)
  ![fun x => D 0 x+2*O 0 x,fun x => D 1 x+O 1 x,
    fun x => D 2 x-O 2 x+K*O 1 x,fun x => D 4 x-O 3 x] j

/-- The finite differential residuals express the radial generator in observed
tensor coordinates exactly, including the automatically satisfied fourth slot. -/
theorem radial_tests_iff {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l K : ℝ) (p : AugmentedIndex → ℝ) (rf : stateField d G 0 p=0)
    (u : idealTangent (actualLocus d G H k l) p) :
    (∀ j,fderiv ℝ (radialResidual d G K j) p u.val=0) ↔
    observedDifferential d G H k l p (physicalOperator pos inj G H k l p 0 rf u)=
      responseGenerator K (observedDifferential d G H k l p u) := by
  let O := observation d G
  let D := fun i => lieReading (O i) (stateField d G 0)
  let U := observedDifferential d G H k l p u
  let W := observedDifferential d G H k l p (physicalOperator pos inj G H k l p 0 rf u)
  have au (i : Fin 5) : HasFDerivAt (O i) (fderiv ℝ (O i) p) p := (observation_analytic d G i p).differentiableAt.hasFDerivAt
  have aw (i : Fin 5) := (lieReading_analytic (observation_analytic d G i p) (state_field_analytic d G 0 p)).differentiableAt.hasFDerivAt
  have value (i : Fin 5) : fderiv ℝ (O i) p u.val=U i := rfl
  have deriv (i : Fin 5) : fderiv ℝ (D i) p u.val=W i :=
    fixed_lie_derivative (observation_analytic d G i p) (state_field_analytic d G 0 p).differentiableAt rf u.val
  have auto : W 3=U 4 := (deriv 3).symm
  have calcRes (j : Fin 4) : fderiv ℝ (radialResidual d G K j) p u.val =
      (![W 0+2*U 0,W 1+U 1,W 2-U 2+K*U 1,W 4-U 3] : Fin 4 → ℝ) j := by
    fin_cases j
    · change fderiv ℝ (fun x => D 0 x+2*O 0 x) p u.val=_
      rw [((aw 0).add ((au 0).const_mul 2)).fderiv]
      change fderiv ℝ (D 0) p u.val+2*fderiv ℝ (O 0) p u.val=_
      rw [deriv,value]; rfl
    · change fderiv ℝ (fun x => D 1 x+O 1 x) p u.val=_
      rw [((aw 1).add (au 1)).fderiv]
      exact congrArg₂ (·+·) (deriv 1) (value 1)
    · change fderiv ℝ (fun x => D 2 x-O 2 x+K*O 1 x) p u.val=_
      rw [(((aw 2).sub (au 2)).add ((au 1).const_mul K)).fderiv]
      change fderiv ℝ (D 2) p u.val-fderiv ℝ (O 2) p u.val+K*fderiv ℝ (O 1) p u.val=_
      rw [deriv,value,value]; rfl
    · change fderiv ℝ (fun x => D 4 x-O 3 x) p u.val=_
      rw [((aw 4).sub (au 3)).fderiv]
      exact congrArg₂ (·-·) (deriv 4) (value 3)
  change _ ↔ W=responseGenerator K U
  simp_rw [calcRes]
  constructor
  · intro residual
    have h0 := residual 0; have h1 := residual 1; have h2 := residual 2; have h3 := residual 3
    funext i; fin_cases i <;> simp [responseGenerator] at * <;> linarith
  · intro eq j
    rw [eq]; fin_cases j <;> simp [responseGenerator]

/-- Construct the radial-equivariant five-coordinate reading from the finite
visibility and response tests, on the actual fixed-data ideal tangent. -/
theorem canonical_tangent_reading {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (G H k l α β δ shear K : ℝ) (ang : β≠0) (ax : δ≠0) (p : AugmentedIndex → ℝ) (rf : stateField d G 0 p=0)
    (visible : ∀ u : idealTangent (actualLocus d G H k l) p,
      (∀ i,fderiv ℝ (observation d G i) p u.val=0) → u=0)
    (responses : ∀ u : idealTangent (actualLocus d G H k l) p,∀ j,fderiv ℝ (radialResidual d G K j) p u.val=0) :
    Nonempty (TangentReading (physicalOperator pos inj G H k l p 0 rf)) := by
  refine ⟨⟨canonicalReading d G H k l p α β δ shear K,
    (canonical_injective_iff d G H k l p α β δ shear K ang ax).2 visible,?_⟩⟩
  intro u i
  change decode α β δ shear K (observedDifferential d G H k l p _) i=_
  rw [(radial_tests_iff pos inj G H k l K p rf u).1 (responses u)]
  exact decode_generator α β δ shear K _ i

end
end Ericksen.Plane.CylinderModes
