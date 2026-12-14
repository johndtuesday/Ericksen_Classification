import Ericksen.LevelSobolevTest
import Ericksen.SobolevLimits

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

private abbrev inverseScale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem upper_gain_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {S : ℝ} (hS : 0 < S)
    (sob : ∀ {v : Space → ℝ}, ContDiff ℝ 1 v → HasCompactSupport v →
      Integrable (fun p => |v p| ^ (10/3 : ℝ)) ∧
      (∫ p, |v p| ^ (10/3 : ℝ)) ^ (3/5 : ℝ) ≤ S * ∫ p, ‖fderiv ℝ v p‖^2)
    {A ψ H C} (h : Law A ψ H C) {lo : ℝ} (hlo : 0 < lo)
    (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j)
    (k : ℝ) (η : Space → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    let w := fun p => max (scalarLift ψ p-k) 0
    let G := cartesianGradient η
    let t := fun p => |η p*w p| ^ (10/3 : ℝ)
    Integrable t ∧ (∫ p, t p) ^ (3/5 : ℝ) ≤ 15*S*(1+8*H/lo)*(∫ p, (w p)^2*pairing (G p) (G p)) := by
  intro w G t
  let u := scalarLift ψ
  let D := cartesianGradient u
  let f := fun p => if k < u p then η p^2 * pairing (D p) (D p) else 0
  let g := fun p => (w p)^2 * pairing (G p) (G p)
  have energy := upper_level_caccioppoli_of_energy_family (Law := Law) h hlo sym lower k hη hc
  change Integrable f ∧ Integrable g ∧ lo*(∫ p, f p) ≤ 8*H*(∫ p, g p) at energy
  obtain ⟨fi,gi,ebd⟩ := energy
  let E := (1+8*H/lo)*(∫ p, g p)
  have nn : 0 ≤ ∫ p, g p := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pairing_nonneg _)
  have hH := (MeridianEnergyFamily.coeff_nonneg h)
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have fbd : (∫ p, g p) + (∫ p, f p) ≤ E := by
    have ff : (∫ p, f p) ≤ 8*H*(∫ p, g p)/lo := (le_div_iff₀ hlo).mpr (by linarith only [ebd])
    dsimp [E]
    calc
      _ ≤ (∫ p, g p) + 8*H*(∫ p, g p)/lo := add_le_add_left ff _
      _ = _ := by ring
  obtain ⟨K,hK,shell⟩ := axis_cutoff_square_energy hη hc
  let eps := fun n => (inverseScale n)^2
  have pos (n : ℕ) : 0 < eps n := by dsimp [eps,inverseScale]; positivity
  have lim : Tendsto eps atTop (𝓝 0) := by simpa [eps,inverseScale] using tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
  let v := fun n => levelTest ψ k η n (eps n)
  let q := fun n p => |v n p|^(10/3:ℝ)
  let z := fun n => 15*S*E+3*S*K*eps n
  have qbd (n : ℕ) : Integrable (q n) ∧ (∫ p, q n p)^(3/5:ℝ) ≤ z n := by
    obtain ⟨rv,cv⟩ := levelTest_regular (MeridianEnergyFamily.phase_regular h) hη hc k n (pos n)
    obtain ⟨iq,sv⟩ := sob rv cv
    refine ⟨iq,sv.trans ?_⟩
    let j := fun p => η p^2 * ‖fderiv ℝ (axisCutoff (eps n)) p‖^2
    let N := ((n:ℝ)+1)^2
    obtain ⟨ij,bj⟩ := shell (pos n)
    change Integrable j at ij
    change (∫ p, j p) ≤ K*(eps n)^2 at bj
    have der : Integrable (fun p => ‖fderiv ℝ (v n) p‖^2) :=
      (((rv.continuous_fderiv le_rfl).norm).pow 2).integrable_of_hasCompactSupport
        ((cv.fderiv ℝ).comp_left (g := fun x => ‖x‖^2) (by simp))
    let rhs := fun p => 3*(N*j p + 5*(g p+f p))
    have ir : Integrable rhs := ((ij.const_mul N).add ((gi.add fi).const_mul 5)).const_mul 3
    have pt : ∀ᵐ p : Space, ‖fderiv ℝ (v n) p‖^2 ≤ rhs p :=
      ae_positive_radius.mono fun p hp => levelTest_derivative_energy (MeridianEnergyFamily.phase_regular h) hη k n (pos n) p hp
    have ci := integral_mono_ae der ir pt
    have intsum : Integrable (fun p => g p + f p) := gi.add fi
    have ijN : Integrable (fun p => N*j p) := ij.const_mul N
    have i5 : Integrable (fun p => 5*(g p+f p)) := intsum.const_mul 5
    simp only [rhs,integral_const_mul,integral_add ijN i5,integral_add gi fi] at ci
    have exactScale : N*(K*(eps n)^2) = K*eps n := by
      dsimp [N,eps,inverseScale]; field_simp; ring
    have small := (mul_le_mul_of_nonneg_left bj (sq_nonneg _)).trans_eq exactScale
    change N*(∫ p, j p) ≤ K*eps n at small
    apply (mul_le_mul_of_nonneg_left ci hS.le).trans
    dsimp only [z]
    nlinarith only [mul_le_mul_of_nonneg_left small hS.le,mul_le_mul_of_nonneg_left fbd hS.le]
  have conv : ∀ᵐ p : Space, Tendsto (fun n => q n p) atTop (𝓝 (t p)) := by
    filter_upwards [ae_positive_radius] with p hp
    have cut : Tendsto (fun n => axisCutoff (eps n) p) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [lim.eventually (gt_mem_nhds (show 0 < radius p.1/2 by positivity))] with n hn
      exact (axisCutoff_one (pos n) (by linarith)).symm
    have ph := (strict_level_profile 0).2.2 (u p-k)
    have prod := cut.mul ((tendsto_const_nhds (x := η p)).mul ph)
    have ab := (continuous_abs.tendsto _).comp prod
    simpa [v,q,t,w,levelTest,u] using ab.rpow_const (p := (10/3:ℝ)) (Or.inr (by norm_num))
  have zlim : Tendsto z atTop (𝓝 (15*S*E)) := by
    simpa [z] using (tendsto_const_nhds (x := 15*S*E)).add ((tendsto_const_nhds (x := 3*S*K)).mul lim)
  have bd (n : ℕ) : (∫ p, q n p) ≤ (z n)^(5/3:ℝ) := by
    have posq : 0 ≤ ∫ p, q n p := integral_nonneg fun p => Real.rpow_nonneg (abs_nonneg _) _
    calc
      _ = ((∫ p, q n p)^(3/5:ℝ))^(5/3:ℝ) := by rw [←Real.rpow_mul posq]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg posq _) (qbd n).2 (by norm_num)
  have posB : 0 ≤ 15*S*E := by positivity
  have big := integrable_limit_of_integral_bounds (fun n => (qbd n).1)
    (fun n => Eventually.of_forall fun p => Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun p => Real.rpow_nonneg (abs_nonneg _) _) conv bd
    (zlim.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 5/3))) (Real.rpow_nonneg posB _)
  refine ⟨big.1,?_⟩
  have powbd := Real.rpow_le_rpow (integral_nonneg (fun p => Real.rpow_nonneg (abs_nonneg _) _)) big.2 (by norm_num : (0:ℝ) ≤ 3/5)
  rw [←Real.rpow_mul posB] at powbd
  norm_num at powbd
  exact powbd.trans_eq (by dsimp [E,g]; ring)

/-- Five-dimensional Sobolev gain for both strict level heights of the actual lifted equation. The constant is independent of all quotient data. Applies to any family satisfying the variational inputs. -/
theorem level_sobolev_gain_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] :
  ∃ S : ℝ, 0 < S ∧ ∀ {A ψ H C}, Law A ψ H C → ∀ {lo : ℝ}, 0 < lo →
  (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
  (∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j) →
  ∀ (k : ℝ) (η : Space → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    let u := scalarLift ψ
    let G := cartesianGradient η
    ∀ w ∈ ({fun p => max (u p-k) 0, fun p => max (k-u p) 0} : Set (Space → ℝ)),
      let t := fun p => |η p*w p| ^ (10/3 : ℝ)
      Integrable t ∧ (∫ p, t p) ^ (3/5 : ℝ) ≤
        S*(1+8*H/lo)*(∫ p, (w p)^2 * pairing (G p) (G p)) := by
  obtain ⟨S,hS,sob⟩ := smooth_five_sobolev
  refine ⟨15*S,by positivity,?_⟩
  intro A ψ H C h lo hlo sym lower k η hη hc u G w hw
  rcases hw with eq | eq
  · subst w; exact upper_gain_of_energy_family (Law := Law) hS sob h hlo sym lower k η hη hc
  · have same : w = fun p => max (k-u p) 0 := eq
    subst w
    have neg (p : Space) : scalarLift (-ψ) p = -scalarLift ψ p := rfl
    simpa only [neg,sub_neg_eq_add,neg_add_eq_sub] using upper_gain_of_energy_family (Law := Law) hS sob (MeridianEnergyFamily.negate h) hlo sym lower (-k) η hη hc

/-- Five-dimensional Sobolev gain for both strict level heights of the
actual lifted equation. The constant is independent of all quotient data. -/
theorem level_sobolev_gain :
  ∃ S : ℝ, 0 < S ∧ ∀ {A ψ H C}, RegularWeightedEquation A ψ H C → ∀ {lo : ℝ}, 0 < lo →
  (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
  (∀ y : P, 0 < y 0 → ∀ v : P, lo * (∑ i, v i^2) ≤ ∑ i, ∑ j, v i * A y i j * v j) →
  ∀ (k : ℝ) (η : Space → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    let u := scalarLift ψ
    let G := cartesianGradient η
    ∀ w ∈ ({fun p => max (u p-k) 0, fun p => max (k-u p) 0} : Set (Space → ℝ)),
      let t := fun p => |η p*w p| ^ (10/3 : ℝ)
      Integrable t ∧ (∫ p, t p) ^ (3/5 : ℝ) ≤
        S*(1+8*H/lo)*(∫ p, (w p)^2 * pairing (G p) (G p)) :=
  @level_sobolev_gain_of_energy_family RegularWeightedEquation inferInstance

end
end Ericksen.Plane.RadialLift
