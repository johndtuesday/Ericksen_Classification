import Ericksen.TwoFlowOrbit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial

/-- An invariant subset inherits all the ambient flow germs along it. -/
def restrictFlowGerms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K S : Set E}
    {V : E → E} (P : CompleteFlowGerms K V) (sub : S ⊆ K)
    (inv : ∀ t, MapsTo (fun y => P.flow (t,y)) S S) : CompleteFlowGerms S V where
  flow := P.flow
  inside := inv
  smooth t x hx := P.smooth t x (sub hx)
  zero x hx := P.zero x (sub hx)
  inverse t x hx := P.inverse t x (sub hx)
  ode t x hx := P.ode t x (sub hx)

/-- Every time slice restricts to a homeomorphism of the invariant set. -/
def flowTimeHomeomorph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {V : E → E} (P : CompleteFlowGerms K V) (t : ℝ) : K ≃ₜ K where
  toEquiv := flowTimePerm P t
  continuous_toFun := continuous_iff_continuousAt.mpr fun x => Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((flow_time_slice_regular P t x).continuousAt.comp continuous_subtype_val.continuousAt)
  continuous_invFun := continuous_iff_continuousAt.mpr fun x => Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((flow_time_slice_regular P (-t) x).continuousAt.comp continuous_subtype_val.continuousAt)

/-- Through every mark the time curve in the invariant set realizes the
actual ambient field velocity at time zero. -/
theorem flow_velocity_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {V : E → E} (P : CompleteFlowGerms K V) (x : K) :
    ∃ γ : ℝ → K, γ 0 = x ∧ HasDerivAt (fun t => (γ t).val) (V x.val) 0 := by
  have base : P.flow (0,x.val) = x.val := (P.zero x.val x.property).self_of_nhds
  refine ⟨fun t => flowTimePerm P t x,Subtype.ext base,?_⟩
  have vel := (P.ode 0 x.val x.property).self_of_nhds
  rwa [base] at vel

/-- Compact affine-action lemma in augmented real coordinates. Under the
stated complete flow germs, the affine bracket and the dimension bound
force an axial zero on the original compact set. -/
theorem compact_affine_axial_zero (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty) (compact : IsCompact K)
    (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K)) ≤ 2)
    (R Z : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (hr : ContDiff ℝ 1 R) (hz : ContDiff ℝ 1 Z)
    (P : CompleteFlowGerms K R) (Q : CompleteFlowGerms K Z)
    (bracket : ∀ x ∈ K, fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x) : ∃ x ∈ K, Z x = 0 := by
  classical
  by_cases ind : ∀ x : K, LinearIndependent ℝ ![R x.val,Z x.val]
  · let G := twoFlowGroup P Q
    letI : ContinuousConstSMul G K := two_flow_continuous_action P Q
    obtain ⟨a,nonempty,closed,atlas⟩ := compact_orbit_projection_atlas K ne compact G (two_flow_representatives P Q) bound
      (fun x => by
        obtain ⟨base,smooth,rank⟩ := two_flow_immersion P Q x (ind x)
        exact ⟨_,_,base,smooth,(smooth.differentiableAt (by norm_num)).hasFDerivAt,rank,
          Eventually.of_forall (two_flow_chart_in_orbit P Q x)⟩)
    let S := Subtype.val '' MulAction.orbit G a
    have sub : S ⊆ K := by rintro _ ⟨y,_,rfl⟩; exact y.property
    let p := restrictFlowGerms P sub (fun t => (two_flow_orbit_invariance P Q a t).1)
    let q := restrictFlowGerms Q sub (fun t => (two_flow_orbit_invariance P Q a t).2)
    choose e L mark proj reg using atlas
    exact False.elim (no_compact_radial_surface S nonempty closed e mark L (fun a y _ => proj a y)
      (fun a u hu => (reg a u hu).differentiableAt (by norm_num)) R Z hr (hz.differentiable (by norm_num))
      (fun y => ind ⟨y.val,sub y.property⟩) (fun y i => by
        fin_cases i
        · exact flow_velocity_curve p y
        · exact flow_velocity_curve q y)
      p.flow 1 zero_lt_one (flowTimeHomeomorph p 1) (fun _ => rfl)
      (fun y t _ => p.smooth t y.val y.property) (fun y t _ => p.ode t y.val y.property)
      (fun y => p.zero y.val y.property) (fun y t _ => bracket _ (sub (p.inside t y.property))))
  · push_neg at ind
    obtain ⟨x,dep⟩ := ind
    have base : Q.flow (0,x.val) = x.val := (Q.zero _ x.property).self_of_nhds
    apply compact_axial_zero_of_rank_drop K R Z (fun t => Q.flow (t,x.val)) compact (hr.differentiable (by norm_num))
      hz (fun t _ => Q.inside t x.property) (fun t _ => (Q.ode t x.val x.property).self_of_nhds) bracket
    rw [base,LinearIndependent.pair_symm_iff]
    exact dep

/-- Polynomial coordinate fields supply the C¹ hypotheses of the compact
affine-action lemma without any assumptions on ambient polynomial degrees. -/
theorem compact_polynomial_affine_axial_zero (K : Set (AugmentedIndex → ℝ)) (ne : K.Nonempty)
    (compact : IsCompact K) (bound : ringKrullDim (AugmentedRing ⧸ vanishingIdeal (complexImage K)) ≤ 2)
    (A B : AugmentedIndex → MvPolynomial AugmentedIndex ℝ)
    (P : CompleteFlowGerms K (polynomialVelocity A)) (Q : CompleteFlowGerms K (polynomialVelocity B))
    (bracket : ∀ x ∈ K, fderiv ℝ (polynomialVelocity B) x (polynomialVelocity A x) -
      fderiv ℝ (polynomialVelocity A) x (polynomialVelocity B x) = polynomialVelocity B x) :
    ∃ x ∈ K, polynomialVelocity B x = 0 :=
  compact_affine_axial_zero K ne compact bound _ _ (contDiff_pi.mpr fun i => state_polynomial_smooth (A i))
    (contDiff_pi.mpr fun i => state_polynomial_smooth (B i)) P Q bracket

end
end Ericksen.Plane
