import Ericksen.PolarCharacteristicEstimate

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame

/-- A single uniform smallness threshold on an open left half-plane suffices.
Forcing K exp(2l) gives the explicit gradient bound 8K exp(2l) at every
point of that same half-plane, uniformly in the real angular label. -/
theorem pole_small_gradient_absorption {F : P → ℂ} {b K : ℝ} (pK : 0≤K)
    (input : ∀ p : P,p 0<b → ContDiffAt ℝ 2 F p ∧ ‖F p‖=1 ∧
      ‖poleLogForcing F p‖≤K*Real.exp (2*p 0))
    (small : ∀ p : P,p 0<b → ‖fderiv ℝ F p‖≤1/32) :
    ∀ p : P,p 0<b → ‖fderiv ℝ F p‖≤(8*K)*Real.exp (2*p 0) := by
  intro p hp
  let cap:={q : P // q 0≤p 0}
  letI : Nonempty cap:=⟨⟨p,le_rfl⟩⟩
  let N (x : cap):=‖fderiv ℝ F x.val‖
  let M:=⨆ x : cap,N x
  let T:=K*Real.exp (2*p 0)
  let R:=T+2*M^2
  have bound : BddAbove (range N) := ⟨1/32,fun _ ⟨z,hz⟩ => hz ▸ small z.val (z.property.trans_lt hp)⟩
  have dominates (q : P) (hq : q 0≤p 0) : ‖fderiv ℝ F q‖≤M:=le_ciSup bound (⟨q,hq⟩:cap)
  have low : 0≤M := (norm_nonneg _).trans (dominates p le_rfl)
  have top : M≤1/32 := ciSup_le fun z => small z.val (z.property.trans_lt hp)
  have pt : 0≤T := mul_nonneg pK (Real.exp_pos _).le
  have pr : 0≤R := by dsimp only [R];positivity
  have reg (q : P) (hq : q 0≤p 0) := (input q (hq.trans_lt hp)).1
  have unit (q : P) (hq : q 0≤p 0) : ∀ᶠ y in 𝓝 q,‖F y‖=1 := by
    filter_upwards [(continuous_apply (0:Fin 2) : Continuous (fun y : P => y 0)).continuousAt.tendsto.eventually
      (Iio_mem_nhds (hq.trans_lt hp))] with y hy
    exact (input y hy).2.1
  have force (q : P) (hq : q 0≤p 0) : ‖poleLogForcing F q‖≤T :=
    (input q (hq.trans_lt hp)).2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) pK)
  have currents:=pole_characteristic_bound (A:=poleAngleCurrent F 0) (B:=poleAngleCurrent F 1) pr
    (fun q hq => ⟨((pole_current_regular (reg q hq) 0).differentiableAt le_rfl),
      ((pole_current_regular (reg q hq) 1).differentiableAt le_rfl)⟩)
    (fun q hq => ⟨(pole_current_column_bound ((reg q hq).differentiableAt (by decide)) (unit q hq) 0).2.trans (dominates q hq),
      (pole_current_column_bound ((reg q hq).differentiableAt (by decide)) (unit q hq) 1).2.trans (dominates q hq)⟩)
    (fun q hq => pole_current_closed (reg q hq) (unit q hq))
    (fun q hq => pole_current_residual_bound (reg q hq) (unit q hq) (dominates q hq) (force q hq))
  have bootstrap : M≤4*R := ciSup_le fun q => (pole_current_operator_bound
    ((reg q.val q.property).differentiableAt (by decide)) (unit q.val q.property)).trans (currents q.val q.property)
  have absorbed : M≤8*T := by dsimp only [R] at bootstrap;nlinarith [mul_nonneg low (sub_nonneg.mpr top)]
  exact (dominates p le_rfl).trans (by simpa [T,mul_assoc] using absorbed)

/-- The exact hypotheses of the §I.7.3 quantitative lemma: unit modulus,
C² regularity, complex forcing of order exp(2l), and uniform o(1) of the
full gradient imply squared-radius gradient decay on the lifted left end. -/
theorem pole_quantitative_angular_rigidity (F : P → ℂ) (a K : ℝ) (pK : 0≤K)
    (input : ∀ p : P,p 0<a → ContDiffAt ℝ 2 F p ∧ ‖F p‖=1 ∧ ‖poleLogForcing F p‖≤K*Real.exp (2*p 0))
    (small : ∀ ε : ℝ,0<ε → ∃ b : ℝ,∀ p : P,p 0<b → ‖fderiv ℝ F p‖≤ε) :
    ∃ b C : ℝ,b≤a ∧ 0≤C ∧ ∀ p : P,p 0<b → ‖fderiv ℝ F p‖≤C*Real.exp (2*p 0) := by
  obtain ⟨b,hb⟩:=small (1/32) (by norm_num)
  exact ⟨min a b,8*K,min_le_left ..,by positivity,pole_small_gradient_absorption pK
    (fun p hp => input p (hp.trans_le (min_le_left ..))) (fun p hp => hb p (hp.trans_le (min_le_right ..)))⟩
end
end Ericksen.Plane.Dilation
