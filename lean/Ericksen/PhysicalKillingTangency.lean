import Ericksen.PrincipalLeafTangency
import Ericksen.KillingTangentGerm
import Ericksen.KillingTangentResolution
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Full coupling persists near the physical mark in every normalized bend
when both direction scales are nonzero. -/
theorem normalized_bends_live_near {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {A C : ℝ} (na : A≠0) (nc : C≠0) (net : physicalPrincipalNet f F J L)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ k,normalizedNetBends L A C k y≠0 := by
  apply Filter.eventually_all.mpr
  intro k
  have raw : netBends L F.base.coords k≠0 := by
    fin_cases k
    exact coupled 2 1 (by decide)
    exact neg_ne_zero.mpr (coupled 1 2 (by decide))
    exact neg_ne_zero.mpr (coupled 2 0 (by decide))
    exact coupled 0 2 (by decide)
    exact coupled 1 0 (by decide)
    exact neg_ne_zero.mpr (coupled 0 1 (by decide))
  have scale : netBendScales A C k≠0 := by
    fin_cases k;exact one_ne_zero;exact nc;exact one_ne_zero;exact na;exact nc;exact na
  exact ((net_bends_smooth net.2.2.2.self_of_nhds.1 k).continuousAt.eventually_ne raw).mono
    fun _ h=>div_ne_zero h scale

/-- No nonzero common Killing germ at a fully coupled ordered physical
mark can be tangent to any prescribed principal foliation on a neighborhood. -/
theorem physical_killing_tangency_exclusion {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y)
    (live : X F.base.coords≠0) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0)
    (n : Fin 3) (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) : False := by
  let ρ:=netRatio (fun i=>(d i)⁻¹)
  have ord : 0<ρ := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  let A:=Real.sqrt ρ
  let C:=Real.sqrt (ρ+1)
  have na : A≠0 := (Real.sqrt_pos.mpr ord).ne'
  have nc : C≠0 := (Real.sqrt_pos.mpr (show 0<ρ+1 by linarith)).ne'
  let e:=normalizedNetField L A C
  let B:=normalizedNetBends L A C
  let Z:=netAuxiliary e B
  have table : ∀ᶠ y in 𝓝 F.base.coords,∀ i k,along (e i) (B k) y=
      netNormalizedTable (fun j=>B j y) (Z y) k i := physical_normalized_evolution pos inj net ord
  apply tangent_killing_germ_impossible n F.base.coords (e n) B Z
  · exact net.2.2.2.mono fun y h k=>((net_bends_smooth h.1 k).div_const _).differentiableAt (by decide)
  · exact table.mono fun _ h=>h n
  filter_upwards [normalized_bends_live_near na nc net coupled,table,physical_normalized_cubic pos inj net ord,
    physical_killing_bend_invariants A C inj net law,physical_leaf_tangent_transport n inj net law tangent,
    net.2.2.2,tangent,law.self_of_nhds.1.continuousAt.eventually_ne live] with y nz rates cubic invariants transport reg zero alive
  refine ⟨nz,?_,cubic.1⟩
  let c:=normalizedNetSpeed L X A C y
  have hnormal : c n=0 := by simp [c,normalizedNetSpeed,netSpeed,zero]
  have nonzero : c≠0 := by
    intro hc
    apply alive
    funext i
    have h : netDirectionScales A C i*(Real.exp (L i y)*X y i)=0 := congrFun hc i
    have unit : netDirectionScales A C i≠0 := by fin_cases i;exact na;exact nc;exact one_ne_zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left unit)).resolve_left (Real.exp_ne_zero _)
  have logZero : along X (L n) y=0 := by
    have h:=transport.2.2
    unfold netLapse along at h
    rw [((reg.1 n).differentiableAt (by decide)).hasFDerivAt.exp.fderiv] at h
    change Real.exp (L n y)*along X (L n) y= -0*_ at h
    simpa using h
  apply tangent_rows_of_velocity n _ _ c nz nonzero hnormal (tangent_normal_lapse_relation L X na nc y n hnormal logZero)
  intro k
  have resolved := normalized_speed_resolution L X A C na nc y (B k)
  change (∑ i,c i*along (e i) (B k) y)=along X (B k) y at resolved
  simp_rw [rates] at resolved
  exact resolved.trans (invariants k)

end
end Ericksen.OneTwist
