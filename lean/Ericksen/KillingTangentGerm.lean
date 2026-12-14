import Ericksen.KillingTangentFirst
import Ericksen.KillingTangentMiddle
import Ericksen.KillingTangentLast
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The pointwise eliminations assembled over all three choices of principal normal. -/
theorem tangent_killing_elimination {n : Fin 3} {B : Vec 6} {Z : V}
    (nz : ∀ k,B k≠0) (rows : tangentKillingRows n B Z) (cubic : netCubic B Z=0) :
    let D := fun k=>netNormalizedTable B Z k n
    tangentFirst n B=0 ∧ (tangentFirstRate n B D=0 → tangentSecond n B=0) ∧
      (tangentSecond n B=0 → tangentSecondRate n B D=0 → False) := by
  fin_cases n
  · exact tangent_first_elimination nz rows
  · exact tangent_middle_elimination nz rows cubic
  · exact tangent_last_elimination nz rows

/-- The ordinary directional derivative of tangentFirst uses the same six
measured rates, at a single point of differentiability. -/
theorem tangent_first_variation (n : Fin 3) (e : V → V) (B : Fin 6 → V → ℝ) (y : V)
    (reg : ∀ k,DifferentiableAt ℝ (B k) y) :
    along e (fun t=>tangentFirst n (fun k=>B k t)) y =
      tangentFirstRate n (fun k=>B k y) (fun k=>along e (B k) y) := by
  fin_cases n
  · change along e (fun t=>B 0 t*B 2 t+B 1 t*B 4 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl
  · change along e (fun t=>B 0 t*B 2 t-B 3 t*B 5 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl
  · change along e (fun t=>B 1 t*B 4 t+B 3 t*B 5 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl

/-- The ordinary directional derivative of tangentSecond uses the same six
measured rates, at a single point of differentiability. -/
theorem tangent_second_variation (n : Fin 3) (e : V → V) (B : Fin 6 → V → ℝ) (y : V)
    (reg : ∀ k,DifferentiableAt ℝ (B k) y) :
    along e (fun t=>tangentSecond n (fun k=>B k t)) y =
      tangentSecondRate n (fun k=>B k y) (fun k=>along e (B k) y) := by
  fin_cases n
  · change along e (fun t=>B 2 t*B 2 t*B 5 t-B 4 t*B 4 t*B 3 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl
  · change along e (fun t=>B 0 t*B 0 t*B 4 t+B 5 t*B 5 t*B 1 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl
  · change along e (fun t=>B 1 t*B 1 t*B 2 t-B 3 t*B 3 t*B 0 t) y = _
    simp (disch := fun_prop) only [net_rate_add, net_rate_sub, net_rate_mul]
    rfl

/-- Two differentiations on successive neighborhoods rule out a germ of
nonzero bends satisfying the measured evolution, cubic, and tangent kernel. -/
theorem tangent_killing_germ_impossible (n : Fin 3) (o : V) (e : V → V)
    (B : Fin 6 → V → ℝ) (Z : V → V)
    (reg : ∀ᶠ y in 𝓝 o,∀ k,DifferentiableAt ℝ (B k) y)
    (table : ∀ᶠ y in 𝓝 o,∀ k,along e (B k) y=netNormalizedTable (fun j=>B j y) (Z y) k n)
    (data : ∀ᶠ y in 𝓝 o,(∀ k,B k y≠0) ∧ tangentKillingRows n (fun k=>B k y) (Z y) ∧
      netCubic (fun k=>B k y) (Z y)=0) : False := by
  have eliminate := data.mono fun y h=>tangent_killing_elimination h.1 h.2.1 h.2.2
  have first := eliminate.mono fun y h=>h.1
  have second : ∀ᶠ y in 𝓝 o,tangentSecond n (fun k=>B k y)=0 := by
    filter_upwards [eventually_eventually_nhds.mpr first,reg,table,eliminate] with y zero smooth rates algebra
    apply algebra.2.1
    rw [← funext rates, ← tangent_first_variation]
    · change fderiv ℝ _ y _=0
      have eq : (fun t=>tangentFirst n (fun k=>B k t)) =ᶠ[𝓝 y] (fun _=>0) := zero
      simp [eq.fderiv_eq]
    · exact smooth
  apply eliminate.self_of_nhds.2.2 second.self_of_nhds
  rw [← funext table.self_of_nhds, ← tangent_second_variation]
  · change fderiv ℝ _ o _=0
    have eq : (fun t=>tangentSecond n (fun k=>B k t)) =ᶠ[𝓝 o] (fun _=>0) := second
    simp [eq.fderiv_eq]
  · exact reg.self_of_nhds

end
end Ericksen.OneTwist
