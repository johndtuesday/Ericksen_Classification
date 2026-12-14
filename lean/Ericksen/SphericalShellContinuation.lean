import Ericksen.AnalyticSphericalCenters

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Away from the centers the signed cubic law and the positive radial
multiplier extend throughout the connected physical solution. -/
theorem spherical_shell_continuation {F:V→V} {U:Set V} (op:IsOpen U) (conn:IsPreconnected U)
    (af:AnalyticOnNhd ℝ F U) (onto:∀ x∈U,Function.Surjective (fderiv ℝ F x))
    {p:V} (hp:p∈U) {e C:ℝ} (offset:C≠0)
    (seed:∀ᶠ x in 𝓝 p,let R:=normRadius x;let r:=normRadius (F x)
      0<R ∧ 0<r ∧ F x=(r/R) • x ∧ r^3=e*R^3+C) :
    ∀ x∈U,let R:=normRadius x;0<R ∧ 0<e*R^3+C ∧ F x=(F4.radius e C R/R) • x := by
  have nz:=exclude_spherical_centers op conn af onto hp offset seed
  let r:=normRadius ∘ F
  have ar : AnalyticOnNhd ℝ r U:=fun x hx=>((spherical_length_reading (F x)).2 (nz x hx).2).comp (af x hx)
  have aR : AnalyticOnNhd ℝ normRadius U:=fun x hx=>(spherical_length_reading x).2 (nz x hx).1
  have pr (x:V) (hx:x∈U) : 0<normRadius x:=(radial_length_square x).2.2 (nz x hx).1
  have eq:= (show AnalyticOnNhd ℝ (fun x=>(r x)^3) U from fun x hx=>(ar x hx).pow 3).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (fun x=>e*(normRadius x)^3+C) U from fun x hx=>(analyticAt_const.mul ((aR x hx).pow 3)).add analyticAt_const)
    conn hp (seed.mono fun x h=>h.2.2.2)
  have row:=af.eqOn_of_preconnected_of_eventuallyEq (show AnalyticOnNhd ℝ (fun x=>(r x/normRadius x) • x) U from
    fun x hx=>((ar x hx).div (aR x hx) (pr x hx).ne').smul analyticAt_id) conn hp (seed.mono fun x h=>h.2.2.1)
  intro x hx
  have vol : (r x)^3=e*(normRadius x)^3+C:=eq hx
  have pos : 0<e*(normRadius x)^3+C:=vol ▸ pow_pos ((radial_length_square _).2.2 (nz x hx).2) 3
  have rad : F4.radius e C (normRadius x)=r x:=(show Odd 3 by decide).pow_injective (R:=ℝ) ((F4.root3_cube pos.le).trans vol.symm)
  exact ⟨pr x hx,pos,by rw [rad];exact row hx⟩
end
end Ericksen.Variable
