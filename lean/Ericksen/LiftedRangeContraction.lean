import Ericksen.EndpointImprovement
import Ericksen.LiftedHarnackReduction

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

set_option maxHeartbeats 600000 in
/-- A fixed fraction of the old interval can be removed on a concentric quarter ball. The contraction factor depends only on the two coefficient bounds. No Harnack or exponential-integrability input is required. Applies to any family satisfying the variational inputs. -/
theorem lifted_quarter_contraction_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop}
    [MeridianEnergyFamily Law] (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ {A ψ C}, Law A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (c : Space) {R a b : ℝ}, 0 < R → a ≤ b → ballRange (scalarLift ψ) c R a b →
      ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ b'-a' ≤ θ*(b-a) ∧
        ballRange (scalarLift ψ) c (R/4) a' b' := by
  obtain ⟨M,hM,logs⟩ := lifted_log_mean_oscillation_of_energy_family (Law := Law) lo H hlo hH
  obtain ⟨D,hD,nest⟩ := lifted_nested_level_estimate_of_energy_family (Law := Law)
  let d := D*(1+8*H/lo)
  have dp : 0 < d := by dsimp [d]; positivity
  obtain ⟨J,hJ,upper⟩ := upper_mass_bound d dp
  let K := Real.sqrt (2*M+1)
  let T := 2*J*Real.sqrt (M*volume.real (fiveBall 1))+1
  have kt : 0 ≤ K := Real.sqrt_nonneg _
  have ts : 2*J*Real.sqrt (M*volume.real (fiveBall 1)) ≤ T := by dsimp [T]; linarith
  have tp : 0 < T := by dsimp [T]; positivity
  obtain ⟨ε,ep,eb,scale⟩ := log_width_fraction kt tp
  let θ := 1-ε/2
  refine ⟨θ,by dsimp [θ]; linarith,by dsimp [θ]; linarith,?_⟩
  intro A ψ C h sym low c R a b hr ab range
  let r := R/2
  have rp : 0 < r := half_pos hr
  have rr : 2*r = R := by dsimp [r]; ring
  have small {p : Space} (hp : p ∈ ellipticBall c (R/4)) : p ∈ ellipticBall c R :=
    lt_trans hp (by linarith : R/4 < R)
  rcases ab.eq_or_lt with eq | lt
  · exact ⟨a,b,le_rfl,eq.le,le_rfl,by simp [eq],range.mono fun _ hx hp => hx (small hp)⟩
  let δ := ε*(b-a)
  have hpδ : 0 < δ := mul_pos ep (sub_pos.mpr lt)
  have δle : δ ≤ b-a := by
    have q := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) (sub_nonneg.mpr lt.le)
    simpa [δ] using q
  let B := ellipticBall c r
  let u := scalarLift ψ
  let v := fun x => Real.log (u x-a+δ)
  let w := fun x => Real.log (scalarLift (-ψ) x-(-b)+δ)
  let m := (∫ x in B, v x)/volume.real B
  let n := (∫ x in B, w x)/volume.real B
  have bound₁ : ∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → a ≤ u p := by
    rw [rr]; exact range.mono (fun _ hx mem => (hx mem).1)
  have bound₂ : ∀ᵐ p : Space, p ∈ ellipticBall c (2*r) → -b ≤ -u p := by
    rw [rr]; exact range.mono (fun _ hx mem => neg_le_neg (hx mem).2)
  have log₁ : IntegrableOn (fun x => (v x-m)^2) B ∧ (∫ x in B, (v x-m)^2)/volume.real B ≤ M := by
    dsimp only [m,v,u,B]
    exact (logs h sym low a δ hpδ c r rp bound₁).2
  have log₂ : IntegrableOn (fun x => (w x-n)^2) B ∧ (∫ x in B, (w x-n)^2)/volume.real B ≤ M := by
    dsimp only [n,w,B]
    exact (logs (MeridianEnergyFamily.negate h) sym low (-b) δ hpδ c r rp bound₂).2
  have bp : 0 < volume.real B := by
    rw [show B = ellipticBall c r from rfl,ellipticBall_volume c rp]
    exact mul_pos fiveBall_unit_volume_pos (pow_pos rp _)
  have alt : ∀ᵐ x ∂volume.restrict B, Real.log ((b-a)/2) ≤ v x ∨ Real.log ((b-a)/2) ≤ w x := by
    filter_upwards with x
    have pos : 0 < (b-a)/2 := by linarith
    by_cases mx : (b-a)/2 ≤ u x-a+δ
    · exact Or.inl (Real.log_le_log pos mx)
    · exact Or.inr (Real.log_le_log pos (by linarith : (b-a)/2 ≤ -u x- -b+δ))
  have far := paired_center_alternative (B := B) (v := v) (w := w) (m := m) (n := n) bp log₁.1 log₂.1 ((div_le_iff₀ bp).mp log₁.2)
    ((div_le_iff₀ bp).mp log₂.2) hM alt
  have gap := scale (b-a) (sub_pos.mpr lt)
  have improve {φ : P → ℝ} (hφ : Law A φ H C) (s t : ℝ)
      (lb : ∀ᵐ x : Space, x ∈ ellipticBall c (2*r) → s ≤ scalarLift φ x)
      (variance : IntegrableOn (fun x => (Real.log (scalarLift φ x-s+δ)-t)^2) B ∧
        (∫ x in B, (Real.log (scalarLift φ x-s+δ)-t)^2)/volume.real B ≤ M)
      (large : Real.log (2*δ)+T ≤ t) :
      ∀ᵐ x : Space, x ∈ ellipticBall c (R/4) → s+δ/2 ≤ scalarLift φ x := by
    have negloc := upper_level_square_locally_integrable_of_energy_family (Law := Law) (MeridianEnergyFamily.negate hφ)
    have neglvl := nest (MeridianEnergyFamily.negate hφ) hlo sym low
    have imp := improve_lower_endpoint (u := scalarLift φ) c rp hpδ tp hM ts negloc
      (fun k Q hQ hk => upper negloc neglvl c rp hQ hk)
      (lb.mono fun _ hx mem => hx (lt_trans mem (by linarith : r < 2*r))) t variance large
    exact imp.mono fun _ hx mem => hx (lt_trans mem (by dsimp [r]; linarith : R/4 < 3*r/4))
  rcases far with f | f
  · have better := improve h a m bound₁ log₁ (gap.trans f)
    refine ⟨a+δ/2,b,by linarith,by linarith,le_rfl,by dsimp [δ,θ]; linarith,?_⟩
    filter_upwards [better,range] with x hx hx' mem
    exact ⟨hx mem,(hx' (small mem)).2⟩
  · have better := improve (MeridianEnergyFamily.negate h) (-b) n bound₂ log₂ (gap.trans f)
    refine ⟨a,b-δ/2,le_rfl,by linarith,by linarith,by dsimp [δ,θ]; linarith,?_⟩
    filter_upwards [better,range] with x hx hx' mem
    have bd := hx mem
    change -b+δ/2 ≤ -u x at bd
    exact ⟨(hx' (small mem)).1,by change u x ≤ b-δ/2; linarith⟩

/-- A fixed fraction of the old interval can be removed on a concentric
quarter ball. The contraction factor depends only on the two coefficient
bounds. No Harnack or exponential-integrability input is required. -/
theorem lifted_quarter_contraction (lo H : ℝ) (hlo : 0 < lo) (hH : 0 ≤ H) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ {A ψ C}, RegularWeightedEquation A ψ H C →
    (∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) →
    (∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) →
    ∀ (c : Space) {R a b : ℝ}, 0 < R → a ≤ b → ballRange (scalarLift ψ) c R a b →
      ∃ a' b' : ℝ, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ b'-a' ≤ θ*(b-a) ∧
        ballRange (scalarLift ψ) c (R/4) a' b' :=
  @lifted_quarter_contraction_of_energy_family RegularWeightedEquation inferInstance lo H hlo hH

end
end Ericksen.Plane.RadialLift
