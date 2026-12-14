import Ericksen.CompleteSectionMetric
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- The quantitative proper quotient supplied by one developed ruler:
the center and signed vertical field, a C² sphere immersion factoring the
whole cover, the metric bounds, and its complete intrinsic length distance. -/
def hasCompleteProperQuotient (G : V → V) : Prop :=
  ∃ (g : Generator (-1)) (q : V),(outwardGenerator g).field q=0 ∧ (∀ z,G z≠q) ∧
    (∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) ∧
    (∀ z,unitOrbitFoot (outwardGenerator g) q (G z)=properCoverQuotient G g q (z 0,z 1)) ∧
    let P:=properCoverQuotient G g q
    (∀ p,ContDiffAt ℝ 2 P p ∧ coneRadius q (P p)=1 ∧ Function.Injective (fderiv ℝ P p)) ∧
      (∃ c C : ℝ,0<c ∧ ∀ p h : ℝ × ℝ,let u:=fderiv ℝ P p h
        c*(h.1^2+h.2^2)≤dot u u ∧ dot u u≤C*(h.1^2+h.2^2)) ∧ completeSectionMetric P

/-- A proper quotient with prescribed positive weighted metric and
comparable principal speeds has the complete length metric just constructed. -/
theorem complete_proper_development {S : ℝ × ℝ → Vec 6 × V} {w : V} {G : V → V}
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (ratios : ∃ ε : ℝ,0<ε ∧ ∀ p i j,ε≤(S p).2 i/(S p).2 j ∧ (S p).2 i/(S p).2 j≤ε⁻¹)
    (an : ∀ z,AnalyticAt ℝ G z) (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 1 w z u v)
    (quot : hasProperCoverQuotient G) : hasCompleteProperQuotient G := by
  obtain ⟨g,q,center,_,away,vert,factor,jets⟩:=quot
  obtain ⟨c,C,hc,bounds⟩:=uniform_proper_sphere_metric S w G g q positive weights ratios an met vert center
  exact ⟨g,q,center,away,vert,factor,jets,⟨c,C,hc,bounds⟩,complete_section_of_energy
    (contDiff_iff_contDiffAt.mpr fun p=>(jets p).1.of_le (by decide)) hc bounds⟩

/-- In the fully coupled proper physical branch with nonzero middle charge,
both marked developments give complete plane metrics and unit-sphere
immersions. The required ratio constants follow from the marked data. -/
theorem physical_complete_proper_quotients {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (middle : netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1≠0) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 1 i o)
    let S:=workParameterPlane pos inj 1 (physicalWorkLift L X o)
    ∃ A B : V → V,A =ᶠ[𝓝 0] (placed F ∘ C) ∧ B =ᶠ[𝓝 0] (placed J ∘ C) ∧
      hasCompleteProperQuotient A ∧ hasCompleteProperQuotient B ∧
      ∀ z,AnalyticAt ℝ A z ∧ AnalyticAt ℝ B z ∧ ∀ u v,
        Tilt.derivativeMetric A z u v=principalCoverMetric S 1 (fun _=>1) z u v ∧
        Tilt.derivativeMetric B z u v=principalCoverMetric S 1 (fun i=>(d i)⁻¹) z u v := by
  obtain ⟨A,B,ea,eb,qa,qb,h⟩:=physical_proper_cover_quotients pos inj net law initial
  obtain ⟨ε,he,rat⟩:=physical_uniform_work_ratios pos inj lo hi net law initial coupled middle
  have positive:=physical_work_plane_positive pos inj net law initial
  exact ⟨A,B,ea,eb,complete_proper_development positive (fun _=>zero_lt_one)
    ⟨ε,he,fun p i=>(rat p i).2⟩ (fun z=>(h z).1) (fun z u v=>((h z).2.2 u v).1) qa,
    complete_proper_development positive (fun i=>inv_pos.mpr (pos i))
    ⟨ε,he,fun p i=>(rat p i).2⟩ (fun z=>(h z).2.1) (fun z u v=>((h z).2.2 u v).2) qb,h⟩
end
end Ericksen.OneTwist
