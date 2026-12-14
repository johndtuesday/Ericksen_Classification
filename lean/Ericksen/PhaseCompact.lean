import Ericksen.PhaseSymbol
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace Ericksen.Phase
open Set Filter Topology Metric
open scoped NNReal BoundedContinuousFunction
noncomputable section

/-- Uniform interior estimate for an inhomogeneous prolonged system. A radial
segment to any point of the closed ball uses the same constant. -/
theorem prolonged_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : P → E) (p : P) (R K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (dz : ∀ z ∈ closedBall p R, DifferentiableAt ℝ Z z)
    (law : ∀ z ∈ closedBall p R, ∀ u : P,
      ‖fderiv ℝ Z z u‖ ≤ K*‖u‖*(‖Z z‖+ε)) {z : P} (hz : z ∈ closedBall p R) :
    ‖Z z‖ ≤ (‖Z p‖+ε)*Real.exp (K*R) := by
  let w := z-p
  let path := fun t : ℝ => p+t • w
  have size : ‖w‖ ≤ R := by simpa [w,mem_closedBall,dist_eq_norm] using hz
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : path t ∈ closedBall p R := by
    rw [mem_closedBall,dist_eq_norm,show path t-p=t • w by simp [path],norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans size
  have path' (t : ℝ) : HasDerivAt path w t := by
    simpa [path] using ((hasDerivAt_id t).smul_const w).const_add p
  let D := fun t => fderiv ℝ Z (path t) w
  have diff (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (Z ∘ path) (D t) t :=
    (dz _ (inside t ht)).hasFDerivAt.comp_hasDerivAt t (path' t)
  let k := K*R
  have est (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖D t‖ ≤ k * ‖(Z ∘ path) t‖ + k*ε := by
    rw [← mul_add]
    exact (law _ (inside t (Ico_subset_Icc_self ht)) w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size hK) (add_nonneg (norm_nonneg _) hε))
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => (diff t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖(Z ∘ path) 0‖ ≤ ‖Z p‖ by simp [path]) est 1 (right_mem_Icc.mpr zero_le_one)
  simp [path,w] at gr
  by_cases hk : k=0
  · simpa [← show k=K*R from rfl,hk,gronwallBound_K0] using
      (le_trans gr (show gronwallBound ‖Z p‖ k (k*ε) 1 ≤ (‖Z p‖+ε)*Real.exp k by
        simp [hk,gronwallBound_K0,hε]))
  · apply gr.trans
    rw [gronwallBound_of_K_ne_0 hk]
    change _ ≤ (‖Z p‖+ε)*Real.exp k
    simp [mul_div_cancel_left₀ _ hk]; nlinarith

/-- Joint Arzelà–Ascoli extraction on a compact planar ball. The Lipschitz
control comes from the actual derivative and the range bound from the base. -/
theorem compact_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : ℕ → P → E) (p : P) (R A : ℝ) (hR : 0≤R) (K : ℝ≥0)
    (base : ∀ n, ‖f n p‖ ≤ A)
    (df : ∀ n, ∀ z ∈ closedBall p R, DifferentiableAt ℝ (f n) z)
    (bound : ∀ n, ∀ z ∈ closedBall p R, ‖fderiv ℝ (f n) z‖₊ ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : P → E,
      TendstoUniformlyOn (fun n => f (φ n)) g atTop (closedBall p R) := by
  classical
  let S := closedBall p R
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall p R)
  have lip (n) := (convex_closedBall p R).lipschitzOnWith_of_nnnorm_fderiv_le (df n) (bound n)
  let F (n : ℕ) : S →ᵇ E := BoundedContinuousFunction.mkOfCompact
    ⟨_,(lip n).to_restrict.continuous⟩
  let T := range F
  have eqn (n : ℕ) (x : S) : F n x = f n x := rfl
  have rangeBound (u : S →ᵇ E) (x : S) (hu : u ∈ T) : u x ∈ closedBall 0 ((K:ℝ)*R+A) := by
    obtain ⟨n,rfl⟩ := hu
    rw [eqn,mem_closedBall,dist_zero_right]
    have hd :=  (lip n).dist_le_mul x x.2 p (mem_closedBall_self hR)
    simpa [dist_eq_norm] using calc
      ‖f n x‖ ≤ dist (f n x) (f n p) + ‖f n p‖ := by simpa using dist_triangle (f n x) (f n p) 0
      _ ≤ _ := add_le_add (hd.trans (mul_le_mul_of_nonneg_left x.2 K.2)) (base n)
  have equi : Equicontinuous ((↑) : T → S → E) := by
    apply equicontinuous_of_continuity_modulus (fun t : ℝ => (K:ℝ)*t)
    · simpa using (tendsto_id.const_mul (K:ℝ) : Tendsto _ (𝓝 (0:ℝ)) _)
    · rintro x y ⟨u,⟨n,rfl⟩⟩
      exact (lip n).to_restrict.dist_le_mul x y
  have compact := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall ..) T rangeBound equi
  obtain ⟨g,_,φ,mono,cv⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self (f := F) n))
  let ext := fun x : P => if h : x ∈ S then g ⟨x,h⟩ else 0
  refine ⟨φ,mono,ext,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have unif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp cv
  filter_upwards [Metric.tendstoUniformly_iff.mp unif ε hε] with n hn x hx
  simpa [ext,show x ∈ S from hx,Function.comp_def,eqn] using hn (⟨x,hx⟩ : S)

abbrev DP := P →L[ℝ] P
abbrev DDP := P →L[ℝ] DP

def D (f : P → P) := fderiv ℝ f
def DD (f : P → P) := fderiv ℝ (D f)

private lemma nnnorm_le_of_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : P →L[ℝ] E) (K : ℝ≥0) (h : ∀ u, ‖T u‖ ≤ K*‖u‖) : ‖T‖₊ ≤ K :=
  T.opNorm_le_bound K.2 h

/-- Bounds through the third derivative of a normalized phase.
The zeroth, first and second order values are bounded only at the base. -/
structure JetBounds (f : P → P) (p : P) (R A : ℝ) (K : ℝ≥0) : Prop where
  value : ‖f p‖≤A
  first : ‖D f p‖≤A
  second : ‖DD f p‖≤A
  reg : ∀ z ∈ closedBall p R, ContDiffAt ℝ 3 f z
  d1 : ∀ z ∈ closedBall p R, ‖D f z‖₊≤K
  d2 : ∀ z ∈ closedBall p R, ‖DD f z‖₊≤K
  d3 : ∀ z ∈ closedBall p R, ∀ u : P, ‖fderiv ℝ (DD f) z u‖≤K*‖u‖

structure C2Converges (f : ℕ → P → P) (g : P → P) (B : Set P) : Prop where
  value : TendstoUniformlyOn f g atTop B
  first : TendstoUniformlyOn (fun n => D (f n)) (D g) atTop B
  second : TendstoUniformlyOn (fun n => DD (f n)) (DD g) atTop B

private lemma subUniform {E : Type*} [PseudoMetricSpace E] {f : ℕ → P → E} {g : P → E} {B : Set P}
    (h : TendstoUniformlyOn f g atTop B) {φ : ℕ → ℕ} (mono : StrictMono φ) :
    TendstoUniformlyOn (fun n => f (φ n)) g atTop B := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε he => mono.tendsto_atTop.eventually (h ε he)

/-- One subsequence for the covectors and both actual derivatives, with a C²
limit on the open ball. -/
theorem compact_C2 (b : ℕ → P → P) (p : P) (R A : ℝ) (hR : 0<R) (K : ℝ≥0)
    (bound : ∀ n, JetBounds (b n) p R A K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : P → P,
      (∀ z ∈ ball p R, ContDiffAt ℝ 2 g z) ∧
      C2Converges (fun n => b (φ n)) g (ball p R) := by
  let B := ball p R
  have r0 (n) (z) (hz : z ∈ closedBall p R) := (bound n).reg z hz
  have r1 (n) (z) (hz : z ∈ closedBall p R) : ContDiffAt ℝ 2 (D (b n)) z :=
    (r0 n z hz).fderiv_right (by norm_num)
  have r2 (n) (z) (hz : z ∈ closedBall p R) : ContDiffAt ℝ 1 (DD (b n)) z :=
    (r1 n z hz).fderiv_right (by norm_num)
  obtain ⟨φ,hφ,g,u0⟩ := compact_fields b p R A hR.le K (fun n => (bound n).value)
    (fun n z hz => (r0 n z hz).differentiableAt (by norm_num)) (fun n => (bound n).d1)
  letI : ProperSpace DP := FiniteDimensional.proper ℝ DP
  obtain ⟨ψ,hψ,g1,u1⟩ := compact_fields (fun n => D (b (φ n))) p R A hR.le K
    (fun n => (bound (φ n)).first) (fun n z hz => (r1 (φ n) z hz).differentiableAt (by norm_num))
    (fun n => (bound (φ n)).d2)
  letI : ProperSpace DDP := FiniteDimensional.proper ℝ DDP
  obtain ⟨θ,hθ,g2,u2⟩ := compact_fields (fun n => DD (b (φ (ψ n)))) p R A hR.le K
    (fun n => (bound (φ (ψ n))).second) (fun n z hz => (r2 (φ (ψ n)) z hz).differentiableAt le_rfl)
    (fun n z hz => nnnorm_le_of_direction _ K ((bound (φ (ψ n))).d3 z hz))
  let seq := φ ∘ ψ ∘ θ
  have U0 := (subUniform (subUniform u0 hψ) hθ).mono (s' := B) ball_subset_closedBall
  have U1 := (subUniform u1 hθ).mono (s' := B) ball_subset_closedBall
  have U2 := u2.mono (s' := B) ball_subset_closedBall
  have db (z) (hz : z ∈ B) : HasFDerivAt g (g1 z) z :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball U1
      (fun n y hy => ((r0 (seq n) y (ball_subset_closedBall hy)).differentiableAt (by norm_num)).hasFDerivAt)
      (fun y hy => U0.tendsto_at hy) hz
  have dd (z) (hz : z ∈ B) : HasFDerivAt g1 (g2 z) z :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball U2
      (fun n y hy => ((r1 (seq n) y (ball_subset_closedBall hy)).differentiableAt (by norm_num)).hasFDerivAt)
      (fun y hy => U1.tendsto_at hy) hz
  have cont : ContinuousOn g2 B := U2.continuousOn (Eventually.of_forall (fun n y hy =>
    (r2 (seq n) y (ball_subset_closedBall hy)).continuousAt.continuousWithinAt))
  refine ⟨seq,hφ.comp (hψ.comp hθ),g,?_,⟨U0,U1.congr_right (fun y hy => (db y hy).fderiv.symm),
    U2.congr_right ?_⟩⟩
  · intro z hz
    exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨_,⟨B,isOpen_ball.mem_nhds hz,db⟩,contDiffAt_one_iff.mpr ⟨_,B,isOpen_ball.mem_nhds hz,cont,dd⟩⟩
  · intro z hz
    have eq : D g =ᶠ[𝓝 z] g1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) fun y hy => (db y hy).fderiv
    exact (dd z hz).fderiv.symm.trans eq.fderiv_eq.symm

end
end Ericksen.Phase
