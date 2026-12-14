import Ericksen.InwardPhysicalExtension
import Ericksen.InwardFirstProfile

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Cartesian Compatibility

/-- With an analytic central ray the measured family has an analytic axial first
profile and a uniform quadratic remainder. The central profile is the actual
derivative of a normalized central analytic trace. -/
theorem inward_measured_profile {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {g : ℝ → AugmentedIndex → ℝ} (ag : AnalyticAt ℝ g 0) (gm : g 0=o) (trace : z j =ᶠ[𝓝[>] 0] g) :
    ∃ (v : ℝ → AugmentedIndex → ℝ) (δ K M : ℝ),0<δ ∧ 0≤K ∧ 0≤M ∧ AnalyticOnNhd ℝ v (Ioo (-δ) δ) ∧
      (∃ g₀ : ℝ → AugmentedIndex → ℝ,AnalyticAt ℝ g₀ 0 ∧ g₀ 0=o ∧ deriv g₀ 0=v 0 ∧ z j =ᶠ[𝓝[>] 0] g₀) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-δ) δ,‖z (j+w) r-o-r • v w‖≤K*r^2 ∧ dist (z (j+w) r) o≤M*r := by
  obtain ⟨P,b,M,an,edge,bp,mp,matchP⟩ := inward_physical_analytic_strip pos inj slope block mix zf pr seed rad ax ag gm trace
  obtain ⟨e,K,ep,kp,av,dv,rem⟩ := inward_uniform_first_profile an edge
  let δ := min b e
  have eSub : Ioo (-δ) δ⊆Ioo (-e) e := fun _ hw => abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_right _ _))
  have bSub : Ioo (-δ) δ⊆Ioo (-b) b := fun _ hw => abs_lt.mp ((abs_lt.mpr hw).trans_le (min_le_left _ _))
  have ez : (0:ℝ)∈Ioo (-e) e := ⟨neg_neg_of_pos ep,ep⟩
  have bz : (0:ℝ)∈Ioo (-b) b := ⟨neg_neg_of_pos bp,bp⟩
  refine ⟨_,δ,K,M,lt_min bp ep,kp,mp,av.mono eSub,⟨fun r => P (r,0),an.comp (f:=fun r : ℝ => (r,0))
    (analyticAt_id.prod analyticAt_const),edge 0,(dv 0 ez).deriv,matchP.mono fun r h => by simpa using (h 0 bz).1⟩,?_⟩
  filter_upwards [matchP,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ep)] with r hp hr small w hw
  exact ⟨(hp w (bSub hw)).1 ▸ rem r ⟨hr,small⟩ w (eSub hw),(hp w (bSub hw)).2⟩

/-- Under the same physical hypotheses, the state is stationary on the whole positive
half-plane or its approach is bounded above and below by positive multiples of radius
on one fixed interval, with a uniformly quadratic first-profile error there. -/
theorem inward_rate_dichotomy {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o : AugmentedIndex → ℝ} (slope : k≠0 ∨ l≠0)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0) (zf : stateField d G 1 o=0)
    {z : ℝ → ℝ → AugmentedIndex → ℝ} {j r₀ : ℝ} (pr : 0<r₀) (seed : z j r₀∈actualLocus d G H k l)
    (rad : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d G 0 (z i r)) r)
    (ax : ∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d G 1 (z i r)) i)
    {g : ℝ → AugmentedIndex → ℝ} (ag : AnalyticAt ℝ g 0) (gm : g 0=o) (trace : z j =ᶠ[𝓝[>] 0] g) :
    (∀ r : ℝ,0<r → ∀ i,z i r=o) ∨
    ∃ (v : ℝ → AugmentedIndex → ℝ) (η c M K : ℝ),0<η ∧ 0<c ∧ 0≤K ∧
      AnalyticOnNhd ℝ v (Ioo (-η) η) ∧ v 0≠0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),∀ w∈Ioo (-η) η,c*r≤dist (z (j+w) r) o ∧ dist (z (j+w) r) o≤M*r ∧
        ‖z (j+w) r-o-r • v w‖≤K*r^2 := by
  obtain ⟨v,δ,K,M,dp,kp,_,av,⟨g₀,a₀,e₀,d₀,t₀⟩,tail⟩ := inward_measured_profile pos inj slope block mix zf pr seed rad ax ag gm trace
  by_cases zero : v 0=0
  · exact Or.inl (inward_zero_amplitude pos inj slope block mix zf pr seed rad ax a₀ e₀ (d₀.trans zero) t₀)
  · have mid : (0:ℝ)∈Ioo (-δ) δ := ⟨neg_neg_of_pos dp,dp⟩
    obtain ⟨η,c,ep,sub,cp,lower⟩ := inward_profile_lower (av 0 mid).continuousAt zero dp
      (tail.mono fun r h w hw => (h w hw).1)
    have inc : Ioo (-η) η⊆Ioo (-δ) δ := fun _ hw => abs_lt.mp ((abs_lt.mpr hw).trans_le sub)
    exact Or.inr ⟨v,η,c,M,K,ep,cp,kp,av.mono inc,zero,(lower.and tail).mono fun r h w hw =>
      ⟨h.1 w hw,(h.2 w (inc hw)).2,(h.2 w (inc hw)).1⟩⟩

end
end Ericksen.Plane.CylinderModes
