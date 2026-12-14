import Ericksen.CartesianMetricPlane

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- The first-kind Christoffel covector, with the factor two retained. -/
def firstKindJet (J : StrainOne) (i j : Fin 3) : V := fun a => J.2 i j a+J.2 j i a-J.2 a i j

/-- The adjugate pairing on first-kind covectors in the measured first jet. -/
def firstKindPair (J : StrainOne) (i j a b : Fin 3) :=
  dotProduct (firstKindJet J i j) ((Matrix.adjugate J.1).mulVec (firstKindJet J a b))

/-- The lower-order part of the angular–axial Euclidean metric identity. -/
def gaussFirstJet (J : StrainOne) := firstKindPair J 1 2 1 2-firstKindPair J 1 1 2 2

/-- The lower-order metric expression is polynomial even at singular input tensors. -/
theorem gauss_first_analytic (J : StrainOne) : AnalyticAt ℝ gaussFirstJet J := by
  have en (i j k : Fin 3) : AnalyticAt ℝ (fun U : StrainOne => U.2 i j k) J :=
    ((componentMap j k).analyticAt _).comp (((ContinuousLinearMap.proj i : (Fin 3 → RulerColumns) →L[ℝ] RulerColumns).analyticAt _).comp analyticAt_snd)
  have first (i j k : Fin 3) : AnalyticAt ℝ (fun U => firstKindJet U i j k) J := ((en i j k).add (en j i k)).sub (en k i j)
  have adj (i j : Fin 3) : AnalyticAt ℝ (fun U : StrainOne => Matrix.adjugate U.1 i j) J :=
    (jet_stress_analytic true i j _).comp analyticAt_fst
  have pair (i j a b : Fin 3) : AnalyticAt ℝ (fun U => firstKindPair U i j a b) J :=
    Finset.univ.analyticAt_sum fun k _ => (first i j k).mul (Finset.univ.analyticAt_sum fun l _ => (adj k l).mul (first a b l))
  exact (pair 1 2 1 2).sub (pair 1 1 2 2)

/-- The bilinear adjugate identity for a row Gram, including singular rows. -/
theorem gram_adjugate_pair (A : Mat) (v w : V) :
    dotProduct (A.mulVec v) ((A*A.transpose).adjugate.mulVec (A.mulVec w))=(A*A.transpose).det*dotProduct w v := by
  have mat : A.transpose*((A*A.transpose).adjugate*A)=(A*A.transpose).det • (1:Mat) := by
    rw [adjugate_mul_distrib,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,mul_adjugate,smul_smul,det_mul,det_transpose]
  calc
    _ = dotProduct (((A*A.transpose).adjugate*A).mulVec w) (A.mulVec v) := by rw [←mulVec_mulVec,dotProduct_comm]
    _ = dotProduct ((A.transpose*((A*A.transpose).adjugate*A)).mulVec w) v := by
      rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec]
    _ = _ := by rw [mat,smul_mulVec_assoc,one_mulVec,smul_dotProduct,smul_eq_mul]

/-- For a smooth placement the first-jet covector is the Gram pairing of its
Hessian column with each of its three first derivative columns. -/
theorem measured_first_kind {F : V → V} (reg : ContDiffAt ℝ ∞ F 0) (i j : Fin 3) :
    let A : Mat := fun a => pd a F 0
    let J := extendJet (fun a (_ : V) => basisVector a) (placementStrain F) 0
    firstKindJet J i j=(2:ℝ) • A.mulVec (pd i (pd j F) 0) := by
  intro A J
  have dc : DifferentiableAt ℝ (placementStrain F) 0 :=
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b => (coordinate_gram_smooth reg a b).differentiableAt (by simp)
  have row (a b c : Fin 3) : J.2 a b c=pd a (metricEntry F b c) 0 :=
    (DFunLike.congr_fun (((componentMap b c).hasFDerivAt.comp 0 dc.hasFDerivAt).fderiv) (basisVector a)).symm
  funext k
  change J.2 i j k+J.2 j i k-J.2 k i j=2*(A k ⬝ᵥ pd i (pd j F) 0)
  rw [row,row,row,←metric_first_kind reg,dotProduct_comm (A k)]; rfl

/-- The second-order angular–axial metric row multiplied by twice the
Gram determinant is a function of the measured first jet alone. -/
theorem measured_gauss_identity {F : V → V} (near : ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ F x) :
    let J := extendJet (fun a (_ : V) => basisVector a) (placementStrain F) 0
    let C := metricEntry F
    2*(Matrix.det J.1)*(pd 1 (pd 1 (C 2 2)) 0+pd 2 (pd 2 (C 1 1)) 0-2*pd 1 (pd 2 (C 1 2)) 0)=gaussFirstJet J := by
  intro J C
  let A : Mat := fun a => pd a F 0
  have gram : J.1=A*A.transpose := by ext i j; rfl
  have pack (i j a b : Fin 3) : firstKindPair J i j a b=4*(Matrix.det J.1)*dot (pd i (pd j F) 0) (pd a (pd b F) 0) := by
    have eq (u v : Fin 3) : firstKindJet J u v=(2:ℝ) • A.mulVec (pd u (pd v F) 0) := measured_first_kind near.self_of_nhds u v
    unfold firstKindPair; rw [eq,eq,gram,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,gram_adjugate_pair,dotProduct_comm (pd a (pd b F) 0)]
    change _=4*_*(pd i (pd j F) 0 ⬝ᵥ pd a (pd b F) 0); ring
  change 2*(Matrix.det J.1)*(_+_-2*_)=firstKindPair J 1 2 1 2-firstKindPair J 1 1 2 2
  rw [show pd 1 (pd 1 (C 2 2)) 0+pd 2 (pd 2 (C 1 1)) 0-2*pd 1 (pd 2 (C 1 2)) 0=_ from angular_axial_metric_second near,pack,pack]; ring

/-- Smoothness of the normalized placement holds on a neighborhood of the mark
for the original smooth chart. -/
theorem placement_smooth_near {d : V} (f : BasedFrame d) (D : Mat) (r : ℝ) :
    ∀ᶠ z in 𝓝 (0:V),ContDiffAt ℝ ∞ (cartesianPlacement f r D) z := by
  let X := rulerPoint f.chart.base.coords r D
  have sm : ContDiff ℝ ∞ X := contDiff_const.add ((Cartesian.linear D.transpose).contDiff.const_smul _)
  have tend := sm.continuous.continuousAt (x:=(0:V)) |>.tendsto
  rw [show X 0=f.chart.base.coords from ruler_point_zero ..] at tend
  filter_upwards [tend.eventually (f.chart.openSource.mem_nhds f.chart.hasBase)] with z hz
  exact (((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hz)).comp z sm.contDiffAt).sub contDiffAt_const).const_smul _

/-- The Euclidean metric row holds on the actual fixed-data state locus with
its physical determinant, using the same ordered words as the visibility test. -/
theorem actual_word_gauss {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    let W := markedWord d G
    2*(∏ i,d i)*(W [1,1] 2 2 x+W [2,2] 1 1 x-2*W [1,2] 1 2 x)=gaussFirstJet (readCartesianState d G x).1.1 := by
  intro W
  have det := actual_strain_determinant pos inj mem
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let D := physicalDirections f s r
  let P := cartesianPlacement f r D
  let C := placementStrain P
  let J := extendJet (fun a (_ : V) => basisVector a) C 0
  have iden := measured_gauss_identity (placement_smooth_near f D r)
  have reading := physical_cartesian_reading f s t hr ss pure pos inj push rad
  have zer : cylindricalMatrix d (dot s.spin s.spin) (normMark f t r)=J.1 :=
    (fixed_strain_initial ..).symm.trans (congrArg (fun j : StrainThree => j.1.1.1) reading)
  rw [zer] at det
  rw [reading,←det]
  have word (a b i j : Fin 3) : W [a,b] i j (normMark f t r)=pd a (pd b (metricEntry P i j)) 0 :=
    marked_word_measured f s t hr ss pure pos inj push rad [a,b] i j
  rw [word,word,word]; exact iden

end
end Ericksen.Plane.CylinderModes
