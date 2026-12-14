import Ericksen.CartesianMixedCurvature

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The variation of the adjugate pairing of two first-kind covectors; the middle argument records the common adjugate variation. -/
def curvaturePairRate (J U : StrainOne) (V : Mat) (i j a b : Fin 3) :=
  ∑ k,∑ l,(firstKindJet U i j k * (Matrix.adjugate (n:=Fin 3) J.1) k l * firstKindJet J a b l+
    firstKindJet J i j k * V k l * firstKindJet J a b l+
    firstKindJet J i j k * (Matrix.adjugate (n:=Fin 3) J.1) k l * firstKindJet U a b l)

/-- Every entry of the curvature differential uses the same derivatives of the adjugate. The product rule holds without a nonsingularity premise. -/
theorem curvature_pair_derivative (J U : StrainOne) (i j a b : Fin 3) :
    fderiv ℝ (fun Z=>firstKindPair Z i j a b) J U=
      curvaturePairRate J U (fun k l=>fderiv ℝ (fun z : StrainOne=>(Matrix.adjugate (n:=Fin 3) z.1) k l) J U) i j a b := by
  let K := fun i j k=>(componentMap j k).comp (jetSlot (some i))+(componentMap i k).comp (jetSlot (some j))-(componentMap i j).comp (jetSlot (some k))
  let adj := fun i j (z : StrainOne)=>(Matrix.adjugate (n:=Fin 3) z.1) i j
  have da (i j) : DifferentiableAt ℝ (adj i j) J := ((jet_stress_analytic true i j _).comp analyticAt_fst).differentiableAt
  have ent (i j k) : (fun z=>firstKindJet z i j k)=K i j k := rfl
  have fn : (fun z=>firstKindPair z i j a b)=fun z => ∑ k,∑ l,(K i j k z*adj k l z)*K a b l z := by
    funext z;unfold firstKindPair dotProduct;apply Finset.sum_congr rfl;intro k _
    simp [mulVec,dotProduct,Finset.mul_sum,mul_assoc,←ent,adj]
  rw [fn]
  let f := fun k l (z : StrainOne)=>(K i j k z*adj k l z)*K a b l z
  have reg (k l) : DifferentiableAt ℝ (f k l) J := (((K i j k).differentiableAt).mul (da k l)).mul (K a b l).differentiableAt
  change fderiv ℝ (fun z=>∑ k,∑ l,f k l z) J U=_
  rw [fderiv_sum (fun k _ => DifferentiableAt.sum fun l _=>reg k l),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [fderiv_sum (fun l _=>reg k l),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl;intro l _
  rw [show fderiv ℝ (f k l) J=_ from ((((K i j k).hasFDerivAt (x:=J)).mul (da k l).hasFDerivAt).mul (K a b l).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,←ent,adj];ring

/-- On every real screw ideal tangent the six-index scalar expansion of each polarized curvature row holds on physical word variations. -/
theorem screw_curvature_word_rate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (u : idealTangent (screwLocus d G H k l) o) (i j a b : Fin 3) :
    let J := screwCartesianJet d G 1
    let p := (J o).1.1
    let q := (fderiv ℝ J o u.val).1.1
    let V := fun k l=>fderiv ℝ (fun z : StrainOne=>(Matrix.adjugate (n:=Fin 3) z.1) k l) p q
    let W := screwWordVariation d G o u.val
    2*(∏ i,d i)*(W [j,b] i a+W [i,a] j b-W [j,a] i b-W [i,b] j a)=
      curvaturePairRate p q V i b j a-curvaturePairRate p q V i a j b := by
  intro J p q V W
  let M := fun i j a b=>wordProbe none (some i) (some j) a b
  let L := (2*(∏ i,d i)) • (M j b i a+M i a j b-M j a i b-M i b j a)
  let K := firstJetProjection
  let F := fun (s t e f : Fin 3) (Z : StrainOne)=>firstKindPair Z s t e f
  let f := fun Z=>F i b j a Z-F i a j b Z
  have af : AnalyticAt ℝ f p := (first_kind_pair_analytic p i b j a).sub (first_kind_pair_analytic p i a j b)
  have aj : AnalyticAt ℝ J o := analyticAt_fst.comp (pitched_jet_reading_analytic d G o)
  have eq : L ∘ J =ᶠ[𝓝[screwLocus d G H k l] o] f ∘ (K ∘ J) := by
    filter_upwards [self_mem_nhdsWithin] with z hz;exact sub_eq_zero.mp (screw_curvature_zero pos inj hz i j a b)
  have der := scalar_tangent_identity u.property ((L.analyticAt _).comp aj) (af.comp (f:=K ∘ J) (x:=o) ((K.analyticAt _).comp aj)) eq
  change fderiv ℝ (L ∘ J) o u.val=fderiv ℝ (f ∘ (K ∘ J)) o u.val at der
  rw [fderiv_comp _ L.differentiableAt aj.differentiableAt,L.fderiv,fderiv_comp (f:=K ∘ J) (g:=f) o af.differentiableAt (K.differentiableAt.comp _ aj.differentiableAt),
    fderiv_comp _ K.differentiableAt aj.differentiableAt,K.fderiv] at der
  change L (fderiv ℝ J o u.val)=fderiv ℝ f p q at der
  rw [show fderiv ℝ f p=_ from ((first_kind_pair_analytic p i b j a).differentiableAt.hasFDerivAt.sub (first_kind_pair_analytic p i a j b).differentiableAt.hasFDerivAt).fderiv] at der
  simpa only [L,M,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,J,screw_probe_variation,curvature_pair_derivative] using der

end
end Ericksen.Plane.CylinderModes
