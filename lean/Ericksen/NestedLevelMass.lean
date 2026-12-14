import Ericksen.LevelSobolevGain
import Ericksen.ConcentricLevelEnergy

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase Classical
open scoped ContDiff
noncomputable section

/-- Squared upper-level excess on a translated Euclidean five-ball. -/
def excessMass (u : Space → ℝ) (c : Space) (r k : ℝ) :=
  ∫ p in ellipticBall c r, (max (u p-k) 0)^2

/-- Single-step integral estimate for the local boundedness iteration. -/
def nestedLevelEstimate (u : Space → ℝ) (d : ℝ) : Prop :=
  ∀ (c : Space) {r R k b : ℝ}, 0 < r → r < R → k < b →
    (R-r)^10*(b-k)^4*(excessMass u c r b)^3 ≤ d^5*(excessMass u c R k)^5

private theorem ball_measurable (c : Space) (R : ℝ) : MeasurableSet (ellipticBall c R) := by
  apply IsOpen.measurableSet
  unfold ellipticBall fiveLength radius
  apply isOpen_lt <;> fun_prop

/-- Local integrability entails integrability on every bounded Euclidean
ball in this product model. -/
theorem integrableOn_ellipticBall {w : Space → ℝ} (hw : LocallyIntegrable w) (c : Space) {R : ℝ} (hR : 0 < R) :
    IntegrableOn w (ellipticBall c R) := by
  obtain ⟨K,_,cut⟩ := elliptic_ball_cutoffs
  obtain ⟨η,_,hc,one,_⟩ := cut c R (R+1) hR (by linarith)
  apply (hw.integrableOn_isCompact hc).mono_set
  intro p hp
  exact subset_tsupport η (by simp [Function.mem_support,one p hp])

private theorem gap_power {x a b : ℝ} (hab : a < b) :
    (b-a)^(4/3:ℝ) * (max (x-b) 0)^2 ≤ |max (x-a) 0|^(10/3:ℝ) := by
  by_cases hx : b < x
  · have pos := sub_pos.mpr (hab.trans hx)
    rw [max_eq_left (sub_nonneg.mpr hx.le),max_eq_left pos.le,abs_of_pos pos]
    have gap := Real.rpow_le_rpow (sub_nonneg.mpr hab.le) (show b-a ≤ x-a by linarith) (by norm_num : (0:ℝ) ≤ 4/3)
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr hx.le) (show x-b ≤ x-a by linarith) 2
    calc
      _ ≤ (x-a)^(4/3:ℝ)*(x-a)^2 := mul_le_mul gap sq (sq_nonneg _) (Real.rpow_nonneg pos.le _)
      _ = _ := by rw [←Real.rpow_natCast (x-a) 2, ←Real.rpow_add pos]; norm_num
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _

private theorem nested_of_gain {u : Space → ℝ} {S K : ℝ} (hS : 0 ≤ S)
    (loc : ∀ k : ℝ, LocallyIntegrable (fun p => (max (u p-k) 0)^2))
    (cut : ∀ (c : Space) (r R : ℝ), 0 < r → r < R →
      ∃ η : Space → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ p ∈ ellipticBall c r, η p = 1) ∧
        ∀ p, pairing (cartesianGradient η p) (cartesianGradient η p) ≤ if p ∈ ellipticBall c R then K/(R-r)^2 else 0)
    (gain : ∀ k : ℝ, ∀ η : Space → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      let w := fun p => max (u p-k) 0
      let G := cartesianGradient η
      let f := fun p => |η p*w p|^(10/3:ℝ)
      Integrable f ∧ (∫ p, f p)^(3/5:ℝ) ≤ S*(∫ p, (w p)^2*pairing (G p) (G p))) :
    nestedLevelEstimate u (S*K) := by
  intro c r R k b hr hR hkb
  obtain ⟨η,reg,comp,one,grad⟩ := cut c r R hr hR
  let w := fun p => max (u p-k) 0
  let W := fun p => max (u p-b) 0
  let f := fun p => |η p*w p|^(10/3:ℝ)
  let G := cartesianGradient η
  obtain ⟨fi,est⟩ := gain k η reg comp
  change Integrable f at fi
  let I := ∫ p, f p
  let g := fun p => (w p)^2*pairing (G p) (G p)
  change I^(3/5:ℝ) ≤ S*(∫ p, g p) at est
  have posI : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have right : (∫ p, g p) ≤ K/(R-r)^2 * excessMass u c R k := by
    obtain ⟨cg,hg⟩ := compact_test_gradient reg comp
    have pc : Continuous (fun v : Space => pairing v v) := by unfold pairing; fun_prop
    have gi := (loc k).integrable_smul_left_of_hasCompactSupport (pc.comp cg)
      (hg.comp_left (g := fun v => pairing v v) (by simp [pairing]))
    have integralG : Integrable g := by simpa only [g,w,G,Function.comp_apply,smul_eq_mul,mul_comm] using gi
    have outer := integrableOn_ellipticBall (loc k) c (hr.trans hR)
    unfold excessMass
    rw [←integral_const_mul,←integral_indicator (ball_measurable c R)]
    apply integral_mono integralG ((integrable_indicator_iff (ball_measurable c R)).mpr (outer.const_mul _))
    intro p
    by_cases mem : p ∈ ellipticBall c R
    · rw [indicator_of_mem mem]
      simpa only [g,G,w,if_pos mem,mul_comm] using mul_le_mul_of_nonneg_left (grad p) (sq_nonneg (w p))
    · rw [indicator_of_not_mem mem]
      simpa only [g,G,if_neg mem,mul_zero] using mul_le_mul_of_nonneg_left (grad p) (sq_nonneg (w p))
  have left : (b-k)^(4/3:ℝ)*excessMass u c r b ≤ I := by
    unfold excessMass
    rw [←integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := ellipticBall c r) fi (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    apply setIntegral_mono_on ((integrableOn_ellipticBall (loc b) c hr).const_mul _) fi.integrableOn (ball_measurable c r)
    intro p hp
    simpa [f,w,one p hp] using (gap_power (x := u p) hkb)
  have nc : 0 ≤ excessMass u c r b := integral_nonneg fun _ => sq_nonneg _
  have gap := sub_pos.mpr hR
  have delta := sub_pos.mpr hkb
  have l3 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg delta.le _) nc) left 3
  have clean : ((b-k)^(4/3:ℝ))^3 = (b-k)^4 := by rw [←Real.rpow_mul_natCast delta.le]; norm_num; exact Real.rpow_natCast _ 4
  rw [mul_pow,clean] at l3
  have z := est.trans (mul_le_mul_of_nonneg_left right hS)
  have z5 := pow_le_pow_left₀ (Real.rpow_nonneg posI _) z 5
  rw [←Real.rpow_mul_natCast posI] at z5
  norm_num at z5
  rw [show I^(3:ℝ) = I^(3:ℕ) from Real.rpow_natCast I 3] at z5
  have both := l3.trans z5
  have mult := mul_le_mul_of_nonneg_left both (pow_nonneg gap.le 10)
  calc
    _ = (R-r)^10*((b-k)^4*(excessMass u c r b)^3) := by ring
    _ ≤ _ := mult
    _ = _ := by field_simp [gap.ne']; ring

/-- The actual upper-level masses satisfy the scale-free one-step estimate with d equal to a universal multiple of 1+8H/lo. Applies to any family satisfying the variational inputs. -/
theorem lifted_nested_level_estimate_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] :
    ∃ K : ℝ, 0 < K ∧ ∀ {A ψ H C}, Law A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    nestedLevelEstimate (scalarLift ψ) (K*(1+8*H/lo)) := by
  obtain ⟨S,hS,sob⟩ := level_sobolev_gain_of_energy_family (Law := Law)
  obtain ⟨K,hK,cut⟩ := elliptic_ball_cutoffs
  refine ⟨S*(K+1),by positivity,?_⟩
  intro A ψ H C h lo hlo sym lower
  have hH := (MeridianEnergyFamily.coeff_nonneg h)
  have cut' (c : Space) (r R : ℝ) (hr : 0<r) (hR : r<R) := cut c r R hr hR
  have calc1 := nested_of_gain (u := scalarLift ψ) (S := S*(1+8*H/lo)) (by positivity)
    (upper_level_square_locally_integrable_of_energy_family (Law := Law) h) cut'
    (fun k η reg comp => sob h hlo sym lower k η reg comp _ (Set.mem_insert _ _))
  intro c r R k b hr hR hkb
  apply (calc1 c hr hR hkb).trans
  have ord : S*(1+8*H/lo)*K ≤ S*(K+1)*(1+8*H/lo) := by nlinarith only [show 0 ≤ S*(1+8*H/lo) by positivity]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ord 5)
    (pow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)

/-- The actual upper-level masses satisfy the scale-free one-step estimate
with d equal to a universal multiple of 1+8H/lo. -/
theorem lifted_nested_level_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ {A ψ H C}, RegularWeightedEquation A ψ H C → ∀ {lo : ℝ}, 0 < lo →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    nestedLevelEstimate (scalarLift ψ) (K*(1+8*H/lo)) :=
  @lifted_nested_level_estimate_of_energy_family RegularWeightedEquation inferInstance

end
end Ericksen.Plane.RadialLift
