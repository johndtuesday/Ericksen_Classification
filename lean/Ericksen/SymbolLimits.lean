import Ericksen.QuotientBalance

namespace Ericksen.Phase
open Set Filter Topology Metric Matrix Ericksen.Local
open scoped NNReal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common bound for the true derivative on a bounded open ball upgrades
pointwise convergence to a constant to uniform convergence, including near the rim. -/
theorem uniform_constant_on_ball {p : P} {R : ℝ} {f : ℕ → P → E} {v : E}
    (jets : UniformJets 1 (ball p R) f) (lim : ∀ x∈ball p R, Tendsto (fun n => f n x) atTop (𝓝 v)) :
    TendstoUniformlyOn f (fun _ => v) atTop (ball p R) := by
  obtain ⟨K,hK,bd⟩ := jets.derivative.values
  have lip (n) : LipschitzOnWith ⟨K,hK⟩ (f n) (ball p R) := by
    apply (convex_ball p R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => (jets.regular n x hx).differentiableAt le_rfl
    · intro x hx; exact ContinuousLinearMap.opNorm_le_of_unit_norm hK
        (fun u hu => bd (n,⟨u,hu.le⟩) x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr; intro ε he
  let r := ε / (2*(K+1))
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨T,sub,finite,cover⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall p R).totallyBounded.subset ball_subset_closedBall) r hr
  have event : ∀ᶠ n in atTop, ∀ y∈T, dist (f n y) v < ε/2 :=
    finite.eventually_all.mpr (fun y hy => Metric.tendsto_nhds.mp (lim y (sub hy)) _ (half_pos he))
  filter_upwards [event] with n hn x hx
  obtain ⟨y,hy,d⟩ := mem_iUnion₂.mp (cover hx)
  have close := (lip n).dist_le_mul x hx y (sub hy)
  have eq : 2*(K+1)*r=ε := by dsimp [r]; field_simp
  change dist x y<r at d
  change dist (f n x) (f n y) ≤ K * dist x y at close
  rw [dist_comm]; exact (dist_triangle _ (f n y) _).trans_lt (by
    nlinarith [hn y hy,mul_le_mul_of_nonneg_left d.le hK])

/-- Uniform second derivatives exclude rapidly oscillating derivatives of an
otherwise pointwise constant limit. A local compactness argument suffices. -/
theorem first_limit_of_constant {S : Set P} (op : IsOpen S) {f : ℕ → P → ℝ} {v : ℝ}
    (jets : UniformJets 2 S f) (lim : ∀ x∈S, Tendsto (fun n => f n x) atTop (𝓝 v))
    {x : P} (hx : x∈S) : Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 0) := by
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let B := closedBall x (R/2)
  have sub : B ⊆ S := (closedBall_subset_ball (half_lt_self hR)).trans inside
  obtain ⟨K,hK,b⟩ := jets.coefficientBounds
  let F := fun n => fderiv ℝ (f n)
  have k1 (n z) (hz : z ∈ B) : ‖F n z‖≤K :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hK ((b n).first z (sub hz))
  have reg (n z) (hz : z∈B) := ((b n).smooth z (sub hz)).fderiv_right (m := 1) (by norm_num)
  have k2 (n z) (hz : z ∈ B) : ‖fderiv ℝ (F n) z‖≤K := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro w hw; apply ContinuousLinearMap.opNorm_le_of_unit_norm hK; intro u hu
    have d := (b n).second z (sub hz) u w hu hw
    change ‖(fderiv ℝ (fun y => F n y u) z) w‖ ≤ K at d
    rw [fderiv_clm_apply ((reg n z hz).differentiableAt le_rfl) (differentiableAt_const u)] at d
    simpa using d
  letI : ProperSpace (P →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ,g,unif⟩ := compact_fields (fun n => F (φ n)) x (R/2) K (half_pos hR).le ⟨K,hK⟩
    (fun n => k1 _ _ (mem_closedBall_self (half_pos hR).le))
    (fun n z hz => (reg _ z hz).differentiableAt le_rfl) (fun n z hz => k2 _ z hz)
  have small := unif.mono (s' := ball x (R/2)) ball_subset_closedBall
  have center : x ∈ ball x (R/2) := mem_ball_self (half_pos hR)
  have eq : HasFDerivAt (fun _ : P => v) (g x) x := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball small
    (fun n y hy => ((b (φ (ψ n))).smooth y (sub (ball_subset_closedBall hy))).differentiableAt (by norm_num) |>.hasFDerivAt)
    (fun y hy => (lim y (sub (ball_subset_closedBall hy))).comp (hφ.comp hψ.tendsto_atTop)) center
  refine ⟨ψ,?_⟩
  simpa only [eq.unique (hasFDerivAt_const v x),Function.comp_def,F] using small.tendsto_at center

/-- One tail and one positive margin control both algebraic denominators on
the whole ball when the two limiting contractions are independent. -/
theorem symbol_tail {S : Set P} {a b : ℕ → P → Sym} {A B : Sym}
    (ua : TendstoUniformlyOn a (fun _ => A) atTop S) (ub : TendstoUniformlyOn b (fun _ => B) atTop S)
    (ell : 0<A 0) (det : 0<discr A) (ind : independent A B) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ n≥N, ∀ x∈S,
      0<a n x 0 ∧ 0<discr (a n x) ∧ η≤|dot (normal (a n x) (b n x)) (normal (a n x) (b n x))| ∧
        η≤|discr (normal (a n x) (b n x))| := by
  let H := fun z : Sym × Sym => normal z.1 z.2
  have hn (i : Fin 3) : Continuous (fun z => H z i) := by
    fin_cases i <;> simp [H,normal,crossProduct,symbol] <;> fun_prop
  have nd : Continuous (fun z => |discr (H z)|) := (((hn 0).mul (hn 2)).sub ((hn 1).pow 2)).abs
  have sq : Continuous (fun z => |dot (H z) (H z)|) := (continuous_finset_sum _ (fun j _ => (hn j).mul (hn j))).abs
  have qpos : 0< |dot (H (A,B)) (H (A,B))| := abs_pos.mpr (fun h => ind (dotProduct_self_eq_zero.mp h))
  have dpos : 0< |discr (H (A,B))| := abs_pos.mpr (normal_det_neg A B ell det ind).ne
  let η := min |dot (H (A,B)) (H (A,B))| |discr (H (A,B))| / 2
  have pos : 0<η := half_pos (lt_min qpos dpos)
  have l₁ : η< |dot (H (A,B)) (H (A,B))| := (half_lt_self (lt_min qpos dpos)).trans_le (min_le_left ..)
  have l₂ : η< |discr (H (A,B))| := (half_lt_self (lt_min qpos dpos)).trans_le (min_le_right ..)
  have cc : Continuous (fun z : Sym × Sym => discr z.1) := by unfold discr; fun_prop
  have ca : Continuous (fun z : Sym × Sym => z.1 0) := (continuous_apply _).comp continuous_fst
  have nb : ∀ᶠ z : Sym × Sym in 𝓝 (A,B), 0<z.1 0 ∧ 0<discr z.1 ∧ η< |dot (H z) (H z)| ∧ η< |discr (H z)| :=
    (ca.continuousAt.tendsto.eventually (Ioi_mem_nhds ell)).and ((cc.continuousAt.tendsto.eventually (Ioi_mem_nhds det)).and
      ((sq.continuousAt.tendsto.eventually (Ioi_mem_nhds l₁)).and (nd.continuousAt.tendsto.eventually (Ioi_mem_nhds l₂))))
  obtain ⟨r,hr,ballsub⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨η,pos,eventually_atTop.mp ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ua r hr,Metric.tendstoUniformlyOn_iff.mp ub r hr] with n ha hb x hx
  have near : (a n x,b n x) ∈ ball (A,B) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨by simpa only [dist_comm (a n x) A] using ha x hx,by simpa only [dist_comm (b n x) B] using hb x hx⟩
  obtain ⟨p,d,u,w⟩ := ballsub near
  exact ⟨p,d,u.le,w.le⟩
end
end Ericksen.Phase
