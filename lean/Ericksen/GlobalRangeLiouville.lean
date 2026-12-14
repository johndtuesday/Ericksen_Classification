import Ericksen.LiftedRangeContraction

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Phase
noncomputable section

/-- Scale-uniform range widths and a strict quarter-ball contraction imply
equality at every pair of continuity points of the representative. The
large-ball interval endpoints may depend on its radius. -/
theorem equal_of_quarter_contraction {u : Space → ℝ} {θ W : ℝ} (hp : 0 < θ) (ht : θ < 1)
    (ranges : ∀ R : ℝ, 0 < R → ∃ a b : ℝ, a ≤ b ∧ b-a ≤ W ∧ ballRange u 0 R a b)
    (shrink : ∀ {R a b : ℝ}, 0 < R → a ≤ b → ballRange u 0 R a b →
      ∃ s t : ℝ, s ≤ t ∧ t-s ≤ θ*(b-a) ∧ ballRange u 0 (R/4) s t)
    {p q : Space} (cp : ContinuousAt u p) (cq : ContinuousAt u q) : u p = u q := by
  have sequence (k : ℕ) : ∀ R : ℝ, 0 < R → ∃ a b : ℝ, a ≤ b ∧ b-a ≤ θ^k*W ∧ ballRange u 0 R a b := by
    induction k with
    | zero => simpa using ranges
    | succ k ih =>
      intro R hR
      obtain ⟨a,b,ab,size,bd⟩ := ih (4*R) (by positivity)
      obtain ⟨s,t,st,sm,localBd⟩ := shrink (by positivity) ab bd
      refine ⟨s,t,st,sm.trans ?_,?_⟩
      · simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left size hp.le
      · simpa only [show 4*R/4 = R by ring] using localBd
  let R := fiveLength p+fiveLength q+1
  have p₀ : 0 ≤ fiveLength p := Real.sqrt_nonneg _
  have q₀ : 0 ≤ fiveLength q := Real.sqrt_nonneg _
  have rp : 0 < R := by dsimp [R]; linarith
  have inside (x : Space) (hx : fiveLength x < R) : x ∈ ellipticBall 0 R := by
    change fiveLength (x-0) < R; rwa [sub_zero]
  have pp := inside p (by dsimp [R]; linarith)
  have qq := inside q (by dsimp [R]; linarith)
  have lim : Tendsto (fun k : ℕ => θ^k*W) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht).mul_const W
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto lim
  filter_upwards with k
  obtain ⟨a,b,_,wd,bd⟩ := sequence k R rp
  have pval := interval_at_continuity bd pp cp
  have qval := interval_at_continuity bd qq cq
  exact (abs_le.mpr ⟨by linarith [pval.1,qval.2],by linarith [pval.2,qval.1]⟩).trans wd

/-- The smooth-coefficient, whole-half-plane Liouville conclusion of §H.6.2. All elliptic estimates needed for this result are proved in the project. Only the equation, ellipticity, regularity and growth data enter. Applies to any family satisfying the variational inputs. -/
theorem weighted_half_plane_liouville_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) :
    ∃ c : ℝ, EqOn ψ (fun _ => c) {y | 0 < y 0} := by
  obtain ⟨θ,hθ,hθ',contract⟩ := lifted_quarter_contraction_of_energy_family (Law := Law) lo H hlo (MeridianEnergyFamily.coeff_nonneg h)
  obtain ⟨M,hM,localBd⟩ := lifted_local_mean_bound_of_energy_family (Law := Law) lo H hlo (MeridianEnergyFamily.coeff_nonneg h)
  let W := M*Real.sqrt (radialFactor*C^2/volume.real (fiveBall 1))
  have nw : 0 ≤ W := mul_nonneg hM (Real.sqrt_nonneg _)
  apply phase_constant_of_equal_continuity_values (MeridianEnergyFamily.phase_regular h).continuousOn
  intro p q cp cq
  apply equal_of_quarter_contraction (W := 2*W) hθ hθ' _ _ cp cq
  · intro R rp
    let L := 4*R/3
    let a := ψ ![L,0]
    have lp : 0 < L := by dsimp [L]; positivity
    have outer := localBd h sym lower L a lp
    have size := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (centered_ball_average (MeridianEnergyFamily.grad_nonneg h) (MeridianEnergyFamily.phase_regular h) (MeridianEnergyFamily.grad_bound h) lp)) hM
    refine ⟨a-W,a+W,by linarith,by linarith,?_⟩
    rw [show R = 3*L/4 by dsimp [L]; ring]
    filter_upwards [outer] with x hx mem
    exact ⟨(sub_le_sub_left size a).trans (hx mem).1,(hx mem).2.trans (add_le_add_left size a)⟩
  · intro R a b rp ab bd
    obtain ⟨s,t,_,st,_,wd,enc⟩ := contract h sym lower 0 rp ab bd
    exact ⟨s,t,st,wd,enc⟩

/-- The smooth-coefficient, whole-half-plane Liouville conclusion of
§H.6.2. All elliptic estimates needed for this result are proved in the
project. Only the equation, ellipticity, regularity and growth data enter. -/
theorem weighted_half_plane_liouville {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) :
    ∃ c : ℝ, EqOn ψ (fun _ => c) {y | 0 < y 0} :=
  @weighted_half_plane_liouville_of_energy_family RegularWeightedEquation inferInstance A ψ H C h lo hlo sym lower

/-- The axis can carry arbitrary representative values. The Cartesian lift of an admissible global quotient phase is a.e. equal to a constant. Applies to any family satisfying the variational inputs. -/
theorem global_lift_ae_constant_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) :
    ∃ a : ℝ, scalarLift ψ =ᵐ[volume] fun _ => a := by
  obtain ⟨a,eq⟩ := weighted_half_plane_liouville_of_energy_family (Law := Law) h hlo sym lower
  refine ⟨a,ae_positive_radius.mono fun p hp => eq (x := ![radius p.1,p.2]) ?_⟩
  exact hp

/-- The axis can carry arbitrary representative values. The Cartesian lift
of an admissible global quotient phase is a.e. equal to a constant. -/
theorem global_lift_ae_constant {A ψ H C} (h : RegularWeightedEquation A ψ H C)
    {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i)
    (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) :
    ∃ a : ℝ, scalarLift ψ =ᵐ[volume] fun _ => a :=
  @global_lift_ae_constant_of_energy_family RegularWeightedEquation inferInstance A ψ H C h lo hlo sym lower

end
end Ericksen.Plane.RadialLift
