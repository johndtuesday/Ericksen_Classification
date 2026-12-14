import Ericksen.NontranslatingKillingRuler
import Ericksen.DevelopedKillingGram
import Ericksen.KillingPlaneArea
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Ericksen.Local Ericksen.Frame Ericksen.Phase
noncomputable section

/-- Continuity of all normalized square-speed shares follows from the
continued positive speed plane and a positive ruler. -/
theorem continuous_killing_shares {S : ℝ × ℝ → Vec 6 × V} (reg : Continuous S)
    (positive : ∀ p i,0<(S p).2 i) {w : V} (weights : ∀ i,0<w i) :
    Continuous (killingShares S w) := by
  have cb (i : Fin 3) : Continuous (fun p=>sectionEnergyWeights S w p i) :=
    continuous_const.mul (((continuous_apply i).comp reg.snd).pow 2)
  exact continuous_pi fun i=>(cb i).div (continuous_finset_sum _ fun j _=>cb j)
    (fun p=>(Finset.sum_pos (fun j _=>mul_pos (weights j) (sq_pos_of_pos (positive p j))) Finset.univ_nonempty).ne')

/-- Complete length metric, infinite area, and the quadratic upper area
bound for all intrinsic balls of the normalized Killing section. -/
def killingSectionGeometry (s : ℝ × ℝ → V) : Prop :=
  (∃ m : MetricSpace (ℝ × ℝ),m.dist=killingLengthDist s ∧
    m.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (ℝ × ℝ)) ∧ @CompleteSpace _ m.toUniformSpace) ∧
  killingPlaneArea s univ=⊤ ∧ ∃ δ>0,∀ p R,
    killingPlaneArea s {q|killingLengthDist s p q<R}≤(ENNReal.ofReal (2*R/δ))^2

/-- Comparable positive speeds on the entire parameter plane suffice for
all three metric and measure conclusions, for any fixed positive ruler. -/
theorem killing_geometry_of_ratios {S : ℝ × ℝ → Vec 6 × V} (reg : Continuous S)
    (positive : ∀ p i,0<(S p).2 i) {w : V} (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) : killingSectionGeometry (killingShares S w) := by
  obtain ⟨δ,hd,share⟩:=killing_shares_uniform S w positive weights he ratio
  have sum p:=(killing_shares_simplex S w p (positive p) weights).2
  have ct:=continuous_killing_shares reg positive weights
  exact ⟨complete_killing_length_metric ct hd (by positivity) (killing_speed_comparison _ hd share sum),
    killing_plane_area_infinite _ hd share sum,δ,hd,killing_ball_area_quadratic _ ct hd share sum⟩

/-- A ruler obtained from the original physical mark has an analytic
development, a spinning generator, and the prescribed measured quotient
with complete length distance and controlled area. The nonzero middle charge
is used only for the global ratio comparison. -/
theorem physical_killing_section_geometry {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (middle : netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1≠0) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X 0 i o)
    let S:=workParameterPlane pos inj 0 (physicalWorkLift L X o)
    ∃ (G : V → V) (g : Generator 0) (w : V),g.rotation≠0 ∧
      ((w=(fun _=>1) ∧ G =ᶠ[𝓝 0] (placed F ∘ C)) ∨ (w=(fun i=>(d i)⁻¹) ∧ G =ᶠ[𝓝 0] (placed J ∘ C))) ∧
      (∀ z,AnalyticAt ℝ G z ∧ fderiv ℝ G z (basisVector 2)=g.field (G z) ∧
        ∀ u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v) ∧
      (∀ p h k,let z:=coverPlaneSlice p
        let D:=fderiv ℝ G z
        normalizedKillingMetric (g.field (G z)) (D (coverPlaneSlice h)) (D (coverPlaneSlice k))=
          killingSectionGram (killingShares S w p) h k) ∧ killingSectionGeometry (killingShares S w) := by
  intro o C S
  obtain ⟨A,B,ea,eb,met⟩:=physical_global_developments pos inj net law initial
  obtain ⟨r,s,spin,vert⟩:=nontranslating_killing_ruler pos inj net law initial coupled A B
    (fun z=>(met z).1) (fun z=>(met z).2.1) ea eb
  have positive:=physical_work_plane_positive pos inj net law initial
  obtain ⟨ε,he,rat⟩:=physical_uniform_work_ratios pos inj lo hi net law initial coupled middle
  have ct : Continuous S:=continuous_iff_continuousAt.mpr fun p=>(work_parameter_plane_analytic pos inj 0 _ p).continuousAt
  have conclusion (G : V → V) (g : Generator 0) (w : V) (weight : ∀ i,0<w i)
      (v : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (me : ∀ z u k,Tilt.derivativeMetric G z u k=principalCoverMetric S 0 w z u k) :
      (∀ p h k,normalizedKillingMetric (g.field (G (coverPlaneSlice p))) (fderiv ℝ G (coverPlaneSlice p) (coverPlaneSlice h))
          (fderiv ℝ G (coverPlaneSlice p) (coverPlaneSlice k))=killingSectionGram (killingShares S w p) h k) ∧
        killingSectionGeometry (killingShares S w) :=
    ⟨fun p h k=>v _ ▸ developed_killing_quotient_gram S w G p (positive p) weight (me _) h k,
      killing_geometry_of_ratios ct positive weight he (fun p i j=>((rat p i).2 j).1)⟩
  rcases spin with spin|spin
  · exact ⟨A,r,_,spin,Or.inl ⟨rfl,ea⟩,fun z=>⟨(met z).1,(vert z).1,fun u v=>((met z).2.2 u v).1⟩,
      conclusion A r _ (fun _=>one_pos) (fun z=>(vert z).1) (fun z u v=>((met z).2.2 u v).1)⟩
  · exact ⟨B,s,_,spin,Or.inr ⟨rfl,eb⟩,fun z=>⟨(met z).2.1,(vert z).2,fun u v=>((met z).2.2 u v).2⟩,
      conclusion B s _ (fun i=>inv_pos.mpr (pos i)) (fun z=>(vert z).2) (fun z u v=>((met z).2.2 u v).2)⟩
end
end Ericksen.OneTwist
