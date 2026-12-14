import Ericksen.AxisEnergy

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
noncomputable section

/-- A four-dimensional transverse shell and a bounded height interval. -/
def cutoffShell (ε L : ℝ) : Set Space :=
  {p | ε ≤ radius p.1 ∧ radius p.1 ≤ 2*ε ∧ |p.2| ≤ L}

private def cutoffBox (ε L : ℝ) : Set Space :=
  Icc (fun _ => -(2*ε) : X) (fun _ => 2*ε) ×ˢ Icc (-L) L

private theorem shell_subset_box (ε L : ℝ) : cutoffShell ε L ⊆ cutoffBox ε L := by
  intro p hp
  have h (i : Fin 4) : |p.1 i| ≤ 2*ε :=
    ((norm_le_pi_norm p.1 i).trans (norm_le_radius p.1)).trans hp.2.1
  exact ⟨⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩,abs_le.mp hp.2.2⟩

private theorem cutoff_box_volume {ε L : ℝ} (he : 0 < ε) (hl : 0 ≤ L) :
    volume.real (cutoffBox ε L) = (4*ε)^4 * (2*L) := by
  have hle : (fun _ => -(2*ε) : X) ≤ (fun _ => 2*ε) := fun _ => by change -(2*ε) ≤ 2*ε; linarith
  rw [cutoffBox, Measure.volume_eq_prod, measureReal_prod_prod, measureReal_def,
    Real.volume_Icc_pi_toReal hle, Real.volume_real_Icc_of_le (by linarith)]
  simp [Fin.prod_univ_four]
  ring

/-- Quantitative cutoff estimate. An integrand bounded by M/ε² on the
transition shell contributes at most 512 L M ε² to the weak formulation. -/
theorem shell_integral_bound (f : Space → ℝ) {ε L M : ℝ}
    (he : 0 < ε) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (bound : ∀ p ∈ cutoffShell ε L, |f p| ≤ M / ε^2) :
    |∫ p in cutoffShell ε L, f p| ≤ 512*L*M*ε^2 := by
  have sub := shell_subset_box ε L
  have finite : volume (cutoffBox ε L) < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have est := norm_setIntegral_le_of_norm_le_const (f := f) (s := cutoffShell ε L) (μ := volume)
    (lt_of_le_of_lt (measure_mono sub) finite) bound
  calc
    _ ≤ M / ε^2 * volume.real (cutoffShell ε L) := est
    _ ≤ M / ε^2 * volume.real (cutoffBox ε L) :=
      mul_le_mul_of_nonneg_left (measureReal_mono sub finite.ne) (by positivity)
    _ = _ := by rw [cutoff_box_volume he hl]; field_simp [he.ne']; ring

theorem pairing_sq_le (v w : Space) :
    (pairing v w)^2 ≤ pairing v v * pairing w w := by
  let f : Fin 5 → ℝ := Fin.cons v.2 v.1
  let g : Fin 5 → ℝ := Fin.cons w.2 w.1
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [f,g,Fin.sum_univ_succ (n := 4),Fin.cons_zero,Fin.cons_succ,pairing,pow_two,
    add_comm] using h

theorem pairing_nonneg (v : Space) : 0 ≤ pairing v v := by
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v.1 i)) (mul_self_nonneg _)

/-- The cutoff flux of the actual lifted constitutive field vanishes at a
quadratic rate. The cutoff-gradient vector and multiplier are only required
to satisfy their bounds on the transition shell. -/
theorem constitutive_shell_integral (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ)
    {H C L ε T B : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (he : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (ha : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (φ : Space → ℝ) (b : Space → Space)
    (hφ : ∀ p ∈ cutoffShell ε L, |φ p| ≤ T)
    (hb : ∀ p ∈ cutoffShell ε L, pairing (b p) (b p) ≤ (B/ε)^2) :
    |∫ p in cutoffShell ε L, φ p * pairing (constitutiveField A ψ p) (b p)| ≤
      512*L*(T*(2*H*C*B))*ε^2 := by
  apply shell_integral_bound _ he hL (by positivity)
  intro p hp
  have hr : 0 < radius p.1 := he.trans_le hp.1
  have op : IsOpen {y : P | 0 < y 0} := isOpen_lt continuous_const (continuous_apply _)
  have fluxle := lifted_flux_square_bound A ψ p.1 p.2 hr
    (hψ.differentiableAt (op.mem_nhds hr)) hH (ha _ hr) grad
  dsimp only at fluxle
  have hinv : C / radius p.1 ≤ C / ε := div_le_div_of_nonneg_left hC he hp.1
  have hsq := (sq_le_sq₀ (div_nonneg hC hr.le) (div_nonneg hC he.le)).mpr hinv
  have prod := (pairing_sq_le (constitutiveField A ψ p) (b p)).trans
    (mul_le_mul (fluxle.trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
      (hb p hp) (pairing_nonneg _) (by positivity))
  have size : |pairing (constitutiveField A ψ p) (b p)| ≤ 2*H*C*B/ε^2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    convert prod using 1
    ring
  rw [abs_mul]
  exact (mul_le_mul (hφ p hp) size (abs_nonneg _) hT).trans_eq (by ring)

end
end Ericksen.Plane.RadialLift
