import Ericksen.CylindricalPhase
import Ericksen.PhaseEstimates

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local
open scoped NNReal
noncomputable section

/-- The unnormalized curl and the two divergence equations in coordinates.
The lower-order divergence coefficients tend to zero in the logarithmic chart.
The bound on each source is local at each fixed point of the box. -/
structure OrbitEquations (c : Cylinder) (q : ℕ → Zoom) where
  source : ℕ → P → Sym
  lower₀ : ℕ → P → P
  lower₁ : ℕ → P → P
  bound : ∀ z ∈ c.patch, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i, |source n z i| ≤ C*(q n).δ
  decay₀ : ∀ z ∈ c.patch, Tendsto (fun n => lower₀ n z) atTop (𝓝 0)
  decay₁ : ∀ z ∈ c.patch, Tendsto (fun n => lower₁ n z) atTop (𝓝 0)
  curl_eq : ∀ z ∈ c.patch, ∀ n, curl (phaseJac (q n).b z)=source n z 0
  div₀_eq : ∀ z ∈ c.patch, ∀ n, contraction ((q n).a z) (phaseJac (q n).b z) =
    source n z 1 - (lower₀ n z 0*(q n).b z 0 + lower₀ n z 1*(q n).b z 1)
  div₁_eq : ∀ z ∈ c.patch, ∀ n, contraction ((q n).c z) (phaseJac (q n).b z) =
    source n z 2 - (lower₁ n z 0*(q n).b z 0 + lower₁ n z 1*(q n).b z 1)

/-- Coefficient interface before estimating any derivatives of the normalized
phase. Only the normalized augmented state at the base is bounded. -/
structure OrbitSystem (c : Cylinder) (q : ℕ → Zoom) where
  patch : Set P
  op : IsOpen patch
  inside : closedBall c.base c.radius ⊆ patch
  K : ℝ
  nonnegative : 0≤K
  scalar : ℕ → P → ℝ
  base : ∀ n, ‖((q n).phase c.base c.base,scalar n c.base)‖≤K
  smooth : ∀ n, ∀ z ∈ patch, ContDiffAt ℝ 3 (fun x => ((q n).phase c.base x,scalar n x)) z
  system : ∀ n, Prolonged (fun x => ((q n).phase c.base x,scalar n x)) patch K

theorem horizontal_of_metrics (c : Cylinder) (q : ℕ → Zoom) (z : P)
    (hK : Tendsto (fun n => (q n).K z) atTop (𝓝 (Real.exp (2*z 0) • c.sourceMetric)))
    (hN : Tendsto (fun n => (q n).N z) atTop (𝓝 (Real.exp (2*z 0) • c.targetMetric)))
    (hV : Tendsto (fun n => (q n).V z) atTop (𝓝 c.targetSpeedSq))
    (hb : Tendsto (fun n => (q n).b z) atTop (𝓝 0)) :
    Tendsto (fun n => (q n).block c.axial z) atTop (𝓝 (Real.exp (2*z 0) • c.pencil)) := by
  have n := tendsto_pi_nhds.mp hN; have k := tendsto_pi_nhds.mp hK
  have b (i : Fin 2) : Tendsto (fun n => (q n).b z i) atTop (𝓝 0) := tendsto_pi_nhds.mp hb i
  apply tendsto_pi_nhds.mpr; intro i; fin_cases i
  · simpa [Zoom.block,horizontal,Cylinder.pencil,mul_sub,mul_left_comm] using
      (((n 0).sub ((k 0).const_mul c.axial)).add (hV.mul ((b 0).pow 2)))
  · simpa [Zoom.block,horizontal,Cylinder.pencil,mul_sub,mul_left_comm] using
      (((n 1).sub ((k 1).const_mul c.axial)).add ((hV.mul (b 0)).mul (b 1)))
  · simpa [Zoom.block,horizontal,Cylinder.pencil,mul_sub,mul_left_comm] using
      (((n 2).sub ((k 2).const_mul c.axial)).add (hV.mul ((b 1).pow 2)))

theorem source_div_amplitude (q : ℕ → Zoom) (p : P) (src : ℕ → ℝ) (C : ℝ)
    (positive : ∀ n, 0<(q n).δ) (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, |src n|≤C*(q n).δ) :
    Tendsto (fun n => ((q n).m p)⁻¹*src n) atTop (𝓝 0) := by
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp small
  have lim : Tendsto (fun n => |C| * Real.sqrt (q n).δ) atTop (𝓝 0) := by simpa using root.const_mul |C|
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [bound] with n hn
  have m := (amplitude_identity ((q n).b p) (D (q n).b p) _ (positive n)).1
  change 0<(q n).m p at m
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr m)]
  have le : Real.sqrt (q n).δ ≤ (q n).m p := by unfold Zoom.m; linarith [norm_nonneg ((q n).b p),norm_nonneg (D (q n).b p)]
  calc
    _ ≤ ((q n).m p)⁻¹*(|C| * (q n).δ) := mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (positive n).le)) (inv_pos.mpr m).le
    _ ≤ _ := by
      rw [← div_eq_inv_mul,(div_le_iff₀ m)]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg (q n).δ)) (abs_nonneg C),
        show |C| * (Real.sqrt (q n).δ)^2=|C| * (q n).δ by rw [Real.sq_sqrt (positive n).le]]

private lemma lower_term (q : ℕ → Zoom) (c : Cylinder) (L : ℕ → P) {z : P} (hz : z ∈ c.patch)
    (hL : Tendsto L atTop (𝓝 0)) (rc : c.Regular)
    {A : ℝ} {K : ℝ≥0} (bounds : ∀ n, JetBounds ((q n).phase c.base) c.base c.radius A K) :
    Tendsto (fun n => L n 0*(q n).phase c.base z 0+L n 1*(q n).phase c.base z 1) atTop (𝓝 0) := by
  have size (n) : ‖(q n).phase c.base z‖ ≤ (K:ℝ)*c.radius+A := by
    have h := bounds n
    have lip := (convex_closedBall c.base c.radius).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (h.reg y hy).differentiableAt (by norm_num)) h.d1
    have d := lip.dist_le_mul z (ball_subset_closedBall hz) c.base (mem_closedBall_self rc.radius_pos.le)
    calc
      _ ≤ dist ((q n).phase c.base z) ((q n).phase c.base c.base)+‖(q n).phase c.base c.base‖ := by
        simpa using dist_triangle ((q n).phase c.base z) ((q n).phase c.base c.base) 0
      _ ≤ _ := add_le_add (d.trans (mul_le_mul_of_nonneg_left (ball_subset_closedBall hz) K.2)) h.value
  have each (i) : Tendsto (fun n => L n i*(q n).phase c.base z i) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => L n i) atTop (𝓝 0) from tendsto_pi_nhds.mp hL i).zero_mul_isBoundedUnder_le
    exact isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (norm_le_pi_norm _ i).trans (size n)))
  simpa using (each 0).add (each 1)

theorem limits_of_orbit_system (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (h : ChartReadings c q)
    (raw : OrbitEquations c q) (aug : OrbitSystem c q) : ChartLimits c q := by
  have bounds (n) := projected_jet_bounds _ c.base c.radius aug.K aug.patch aug.op rc.radius_pos.le
    aug.inside aug.nonnegative (aug.base n) (aug.smooth n) (aug.system n)
  have base (n) : (q n).m c.base≠0 := (amplitude_identity _ _ _ (h.positive n)).1.ne'
  have jac (n) (z) (hz : z ∈ c.patch) (i j) :
      phaseJac ((q n).phase c.base) z i j=((q n).m c.base)⁻¹*phaseJac (q n).b z i j := by
    have reg := ((bounds n).reg z (ball_subset_closedBall hz)).differentiableAt (by norm_num)
    have actual : DifferentiableAt ℝ (q n).b z := by
      have scaled := reg.const_smul ((q n).m c.base)
      change DifferentiableAt ℝ (fun x => (q n).m c.base • (((q n).m c.base)⁻¹ • (q n).b x)) z at scaled
      simpa only [smul_smul,mul_inv_cancel₀ (base n),one_smul] using scaled
    have dj := ((differentiableAt_pi.mp actual j).hasFDerivAt.const_mul (((q n).m c.base)⁻¹)).fderiv
    exact DFunLike.congr_fun dj (basisVector i)
  have src (i) (z) (hz : z ∈ c.patch) : Tendsto (fun n => ((q n).m c.base)⁻¹*raw.source n z i) atTop (𝓝 0) := by
    obtain ⟨C,H⟩ := raw.bound z hz
    exact source_div_amplitude q c.base _ C h.positive h.small (H.mono fun n hn => hn i)
  have contract (a : ℕ → P → Sym) (i : Fin 3) (l : ℕ → P → P) (z) (hz : z ∈ c.patch)
      (hl : Tendsto (fun n => l n z) atTop (𝓝 0))
      (law : ∀ n, contraction (a n z) (phaseJac (q n).b z) = raw.source n z i -
        (l n z 0*(q n).b z 0+l n z 1*(q n).b z 1)) :
      Tendsto (fun n => contraction (a n z) (phaseJac ((q n).phase c.base) z)) atTop (𝓝 0) := by
    have eq (n) : contraction (a n z) (phaseJac ((q n).phase c.base) z) =
        ((q n).m c.base)⁻¹*raw.source n z i -
        (l n z 0*(q n).phase c.base z 0+l n z 1*(q n).phase c.base z 1) := by
      have := law n
      simp only [contraction,jac n z hz,Zoom.phase,Pi.smul_apply,smul_eq_mul] at this ⊢
      linear_combination ((q n).m c.base)⁻¹*this
    rw [funext eq]
    simpa using (src i z hz).sub (lower_term q c _ hz hl rc bounds)
  refine ⟨h,⟨_,_,bounds⟩,?_,fun z hz => contract _ 1 _ z hz (raw.decay₀ z hz) (raw.div₀_eq z hz),
    fun z hz => contract _ 2 _ z hz (raw.decay₁ z hz) (raw.div₁_eq z hz)⟩
  intro z hz
  apply (src 0 z hz).congr
  intro n
  have := raw.curl_eq z hz n
  simp only [curl,jac n z hz] at this ⊢
  linear_combination -((q n).m c.base)⁻¹*this

/-- Quotient-coordinate version of Lemma H.1 starting with the unnormalized
orbit equations and normalized augmented-system coefficients. -/
theorem phase_of_orbit_system (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (h : ChartReadings c q)
    (raw : OrbitEquations c q) (aug : OrbitSystem c q) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧
      c.lo<c.axial ∧ c.axial<c.hi ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P,
        ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.patch :=
  cylindrical_phase c q rc (limits_of_orbit_system c q rc h raw aug)

end
end Ericksen.Phase
