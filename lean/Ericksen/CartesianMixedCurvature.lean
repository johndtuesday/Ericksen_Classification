import Ericksen.CylinderCurrentCurl

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
open scoped ContDiff

/-- Second derivative of a metric component in a Cartesian development, with all four product-rule terms retained. -/
theorem cartesian_metric_product {F : V → V} {x : V} (near : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ F z) (i j a b : Fin 3) :
    pd i (pd j (metricEntry F a b)) x=dot (pd i (pd j (pd a F)) x) (pd b F x)+
    dot (pd j (pd a F) x) (pd i (pd b F) x)+dot (pd i (pd a F) x) (pd j (pd b F) x)+
    dot (pd a F x) (pd i (pd j (pd b F)) x) := by
  let prod := fun (u v : V → V) => fun y=>dot (u y) (v y)
  have step {u v : V → V} {z : V} (du : ContDiffAt ℝ ∞ u z) (dv : ContDiffAt ℝ ∞ v z) (k : Fin 3) :
      pd k (prod u v) z=prod (pd k u) v z+prod u (pd k v) z := Tilt.dot_derivative (fun _=>basisVector k) u v (du.differentiableAt (by simp)) (dv.differentiableAt (by simp))
  have regular {u v : V → V} (du : ContDiffAt ℝ ∞ u x) (dv : ContDiffAt ℝ ∞ v x) : DifferentiableAt ℝ (prod u v) x :=
    DifferentiableAt.sum (u:=Finset.univ) fun n _ => (differentiableAt_pi.mp (du.differentiableAt (by simp)) n).mul (differentiableAt_pi.mp (dv.differentiableAt (by simp)) n)
  have h := near.self_of_nhds
  have e := pd_congr (near.mono fun z reg=>step (pd_smooth reg a) (pd_smooth reg b) j) i
  change pd i (pd j (metricEntry F a b)) x=pd i (fun z=>prod (pd j (pd a F)) (pd b F) z+prod (pd a F) (pd j (pd b F)) z) x at e
  rw [e,pd,fderiv_add (regular (pd_smooth (pd_smooth h a) j) (pd_smooth h b)) (regular (pd_smooth h a) (pd_smooth (pd_smooth h b) j)),ContinuousLinearMap.add_apply]
  change pd i (prod (pd j (pd a F)) (pd b F)) x+pd i (prod (pd a F) (pd j (pd b F))) x=_
  rw [step (pd_smooth (pd_smooth h a) j) (pd_smooth h b),step (pd_smooth h a) (pd_smooth (pd_smooth h b) j)]
  unfold prod;ring

/-- All polarized Euclidean metric identities hold on the physical development, including curvature components with three distinct coordinate labels. -/
theorem polarized_metric_second {F : V → V} {x : V} (near : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ F z) (i j a b : Fin 3) :
    pd j (pd b (metricEntry F i a)) x+pd i (pd a (metricEntry F j b)) x-
      pd j (pd a (metricEntry F i b)) x-pd i (pd b (metricEntry F j a)) x=
      2*(dot (pd i (pd b F) x) (pd j (pd a F) x)-dot (pd i (pd a F) x) (pd j (pd b F) x)) := by
  have two (i j : Fin 3) := pd_commute near.self_of_nhds i j
  have outer (i j a : Fin 3) := pd_commute (pd_smooth near.self_of_nhds a) i j
  have inner (i j a : Fin 3) := pd_congr (near.mono fun _ reg=>pd_commute reg j a) i
  simp only [cartesian_metric_product near,outer,inner,two,dot,mul_comm]
  ring

/-- The polarized curvature row, in terms of the Cartesian strain through second order at a fixed determinant. -/
def screwCurvatureRow (d : V) (i j a b : Fin 3) (J : StrainThree) :=
  2*(∏ i,d i)*(wordProbe none (some j) (some b) i a J+wordProbe none (some i) (some a) j b J-
    wordProbe none (some j) (some a) i b J-wordProbe none (some i) (some b) j a J)-
    (firstKindPair J.1.1 i b j a-firstKindPair J.1.1 i a j b)

/-- The adjugate pairing of first-kind covectors is polynomial in a Cartesian first jet. -/
theorem first_kind_pair_analytic (J : StrainOne) (i j a b : Fin 3) : AnalyticAt ℝ (fun U=>firstKindPair U i j a b) J := by
  have en (i j k : Fin 3) : AnalyticAt ℝ (fun U : StrainOne => U.2 i j k) J :=
    ((componentMap j k).analyticAt _).comp (((ContinuousLinearMap.proj i : (Fin 3 → RulerColumns) →L[ℝ] RulerColumns).analyticAt _).comp analyticAt_snd)
  have first (i j k : Fin 3) : AnalyticAt ℝ (fun U => firstKindJet U i j k) J := ((en i j k).add (en j i k)).sub (en k i j)
  have adj (i j : Fin 3) : AnalyticAt ℝ (fun U : StrainOne => Matrix.adjugate U.1 i j) J := (jet_stress_analytic true i j _).comp analyticAt_fst
  exact Finset.univ.analyticAt_sum fun k _ => (first i j k).mul (Finset.univ.analyticAt_sum fun l _ => (adj k l).mul (first a b l))


/-- The complete four-index Euclidean curvature identity is valid on the based Cartesian strain jet of every smooth placement. -/
theorem measured_polarized_gauss {F : V → V} (near : ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ F x) (i j a b : Fin 3) :
    let J := extendJet (fun k (_ : V) => basisVector k) (placementStrain F) 0
    let C := metricEntry F
    2*(Matrix.det J.1)*(pd j (pd b (C i a)) 0+pd i (pd a (C j b)) 0-pd j (pd a (C i b)) 0-pd i (pd b (C j a)) 0)=
      firstKindPair J i b j a-firstKindPair J i a j b := by
  intro J C
  let A : Mat := fun a => pd a F 0
  have gram : J.1=A*A.transpose := by ext i j; rfl
  have pack (i j a b : Fin 3) : firstKindPair J i j a b=4*(Matrix.det J.1)*dot (pd i (pd j F) 0) (pd a (pd b F) 0) := by
    have eq (u v : Fin 3) : firstKindJet J u v=(2:ℝ) • A.mulVec (pd u (pd v F) 0) := measured_first_kind near.self_of_nhds u v
    unfold firstKindPair; rw [eq,eq,gram,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,gram_adjugate_pair,dotProduct_comm (pd a (pd b F) 0)]
    change _=4*_*(pd i (pd j F) 0 ⬝ᵥ pd a (pd b F) 0); ring
  rw [show pd j (pd b (C i a)) 0+pd i (pd a (C j b)) 0-pd j (pd a (C i b)) 0-pd i (pd b (C j a)) 0=_ from polarized_metric_second near i j a b,pack,pack];ring

/-- Every actual screw state satisfies all polarized curvature rows at the original fixed spectrum. -/
theorem screw_curvature_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (i j a b : Fin 3) :
    screwCurvatureRow d i j a b (screwCartesianJet d G 1 x)=0 := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  let D := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let F := cartesianPlacement f r D
  let C := placementStrain F
  have smooth := normalized_gram_smooth f pr.ne' D
  have word (a b i j : Fin 3) : wordProbe none (some a) (some b) i j (measuredThirdJet C 0)=pd a (pd b (metricEntry F i j)) 0 :=
    measured_cartesian_word_probe _ smooth none (some a) (some b) i j
  have det := (normalized_placement_spectral_germ f pos inj pr D ((gram_unit_matrix _).mpr
    (physical_screw_basis_proper s ss axis pr rad).1) 0).self_of_nhds
  have determinant : (show Mat from C 0).det=∏ i,d i := by simpa only [zero_smul,sub_zero] using det
  rw [pitched_placement_third_jet f pos inj s t ss push axis pr rad]
  apply sub_eq_zero.mpr
  change 2*(∏ i,d i)*(_+_-_-_)=_
  rw [word,word,word,word,←determinant]
  exact measured_polarized_gauss (placement_smooth_near f D r) i j a b

end
end Ericksen.Plane.CylinderModes
