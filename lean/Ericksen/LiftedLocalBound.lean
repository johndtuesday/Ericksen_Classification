import Ericksen.LocalLevelBound

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- Scale-independent local L²-to-essential-supremum estimate for the actual lift. The same constant works for both signs, all shifts and scales and every admissible phase at the fixed coefficient bounds lo,H. Applies to any family satisfying the variational inputs. -/
theorem lifted_local_mean_bound_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, Law A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (L a : ℝ), 0 < L →
      let u := scalarLift ψ
      let S := M*Real.sqrt ((∫ p in fiveBall L, (u p-a)^2) / volume.real (fiveBall L))
      ballRange u 0 (3*L/4) (a-S) (a+S) := by
  obtain ⟨K,hK,nest⟩ := lifted_nested_level_estimate_of_energy_family (Law := Law)
  let d := K*(1+8*H/lo)
  have dp : 0 < d := by dsimp [d]; positivity
  obtain ⟨J,hJ,upper⟩ := upper_mass_bound d dp
  let ω := volume.real (fiveBall 1)
  have op : 0 < ω := fiveBall_unit_volume_pos
  refine ⟨J*Real.sqrt ω,by positivity,?_⟩
  intro A ψ C h sym lower L a hL u S
  let v := scalarLift (-ψ)
  let Q := excessMass u 0 L a + excessMass v 0 L (-a)
  have big1 : 0 ≤ excessMass u 0 L a := integral_nonneg fun _ => sq_nonneg _
  have big2 : 0 ≤ excessMass v 0 L (-a) := integral_nonneg fun _ => sq_nonneg _
  have qnn : 0 ≤ Q := add_nonneg big1 big2
  have up := upper (upper_level_square_locally_integrable_of_energy_family (Law := Law) h) (nest h hlo sym lower) 0 hL qnn (le_add_of_nonneg_right big2)
  have low := upper (upper_level_square_locally_integrable_of_energy_family (Law := Law) (MeridianEnergyFamily.negate h)) (nest (MeridianEnergyFamily.negate h) hlo sym lower) 0 hL qnn (le_add_of_nonneg_left big1)
  have same : fiveBall L = ellipticBall 0 L := by
    ext p
    rw [mem_fiveBall_iff_length hL]
    change fiveLength p < L ↔ fiveLength (p-0) < L
    rw [sub_zero]
  have q : Q = ∫ p in fiveBall L, (u p-a)^2 := by
    dsimp only [Q,excessMass]
    rw [same,←integral_add (integrableOn_ellipticBall (upper_level_square_locally_integrable_of_energy_family (Law := Law) h a) 0 hL)
      (integrableOn_ellipticBall (upper_level_square_locally_integrable_of_energy_family (Law := Law) (MeridianEnergyFamily.negate h) (-a)) 0 hL)]
    apply integral_congr_ae
    filter_upwards with p
    change (max (u p-a) 0)^2 + (max (-u p- -a) 0)^2 = _
    by_cases e : a ≤ u p
    · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (by linarith : -u p- -a ≤ 0)]; ring
    · rw [max_eq_right (by linarith : u p-a ≤ 0),max_eq_left (by linarith : 0 ≤ -u p- -a)]; ring
  have ht : J*Real.sqrt (Q/L^5) = S := by
    dsimp only [S]
    rw [←q,fiveBall_volume hL]
    change J*Real.sqrt (Q/L^5) = J*Real.sqrt ω*Real.sqrt (Q/(ω*L^5))
    rw [mul_assoc,←Real.sqrt_mul op.le]
    congr 2
    field_simp [op.ne',hL.ne']; ring
  filter_upwards [up,low] with p hp hq
  intro mem
  have upperP := hp mem
  have lowerP := hq mem
  change -u p ≤ -a+J*Real.sqrt (Q/L^5) at lowerP
  rw [ht] at upperP lowerP
  exact ⟨by linarith,upperP⟩

/-- Scale-independent local L²-to-essential-supremum estimate for the actual
lift. The same constant works for both signs, all shifts and scales and every
admissible phase at the fixed coefficient bounds lo,H. -/
theorem lifted_local_mean_bound (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A ψ C}, RegularWeightedEquation A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (L a : ℝ), 0 < L →
      let u := scalarLift ψ
      let S := M*Real.sqrt ((∫ p in fiveBall L, (u p-a)^2) / volume.real (fiveBall L))
      ballRange u 0 (3*L/4) (a-S) (a+S) :=
  @lifted_local_mean_bound_of_energy_family RegularWeightedEquation inferInstance lo H hlo hH

end
end Ericksen.Plane.RadialLift
