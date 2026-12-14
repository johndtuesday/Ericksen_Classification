import Ericksen.AnnularGlobalInverse
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- The uniformly positive proper-similarity alternative is impossible
even for one ruler. The inverse on punctured space would map the compact
unit shell to a set meeting every first-coordinate value in the cover. -/
theorem proper_cover_ratios_impossible (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V)
    (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i)
    (an : ∀ z,AnalyticAt ℝ G z) (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 1 w z u v)
    (quot : hasProperCoverQuotient G) :
    ¬∃ ε : ℝ,0<ε ∧ ∀ p i j,ε≤(S p).2 i/(S p).2 j := by
  rintro ⟨ε,he,rat⟩
  obtain ⟨g,q,center,_,away,vert,_,_⟩:=quot
  obtain ⟨c,hc,bound⟩:=proper_development_annular_bound S w G g q positive weights he rat met vert center
  obtain ⟨H,eq⟩:=annular_development_homeomorphism an q away
    (fun z=>cover_development_derivative_bijective positive 1 weights G z (met z)) hc bound
  apply unit_shell_forbids_left_inverse G q away _ H.symm H.symm.continuous (eq ▸ H.left_inv)
  intro r;obtain ⟨z,h,_,unit⟩:=proper_vertical_unit_shell an g q center away vert (r,0)
  exact ⟨z,h,unit⟩

/-- On a fully coupled normalized physical principal chart with positive
marked speeds, rate one forces the middle work charge to vanish. -/
theorem physical_proper_middle_charge_zero {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    netWorkCharges (netWorkLambda d) (netOrderedWorks L X F.base.coords) 1=0 := by
  by_contra nz
  obtain ⟨ε,he,rat⟩:=physical_uniform_work_ratios pos inj lo hi net law initial coupled nz
  obtain ⟨A,_,_,_,quot,_,met⟩:=physical_proper_cover_quotients pos inj net law initial
  exact proper_cover_ratios_impossible _ _ A (physical_work_plane_positive pos inj net law initial)
    (fun _=>zero_lt_one) (fun z=>(met z).1) (fun z u v=>((met z).2.2 u v).1) quot
    ⟨ε,he,fun p i j=>((rat p i).2 j).1⟩

/-- The remaining proper branch has null middle-pole lapse quadratic
form at the physical mark, with both individual transverse readings nonzero. -/
theorem physical_proper_null_lapse {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let o:=F.base.coords
    netLapseNorm L (fun i=>d i-d 1) 1 0 2 o=0 ∧ netLapseForm L 1 0 o≠0 ∧ netLapseForm L 1 2 o≠0 := by
  exact coupled_null_middle_lapse inj L X _ ((net.2.2.2.self_of_nhds.1 1).differentiableAt (by decide))
    (initial 1).ne' coupled (physical_proper_middle_charge_zero pos inj lo hi net law initial coupled)
end
end Ericksen.OneTwist
