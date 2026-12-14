import Ericksen.PhaseCompact

namespace Ericksen.Phase
open Set Filter Topology Metric
open scoped NNReal
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dir (u : P) (f : P → E) (z : P) := fderiv ℝ f z u

private lemma dir_smooth {f : P → E} {z : P} {n : ℕ} (h : ContDiffAt ℝ (n+1) f z) (u : P) :
    ContDiffAt ℝ n (dir u f) z :=
  (h.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

private lemma dir_apply (A : P → E →L[ℝ] F) (w : P → E) (u z : P)
    (dA : DifferentiableAt ℝ A z) (dw : DifferentiableAt ℝ w z) :
    dir u (fun x => A x (w x)) z = dir u A z (w z) + A z (dir u w z) := by
  simp only [dir,fderiv_clm_apply dA dw,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]; abel

private lemma dir_add (f g : P → E) (u z : P) (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) :
    dir u (fun x => f x+g x) z = dir u f z+dir u g z := by simp [dir,fderiv_add df dg]

private lemma dir_eq {f g : P → E} {z : P} (h : f =ᶠ[𝓝 z] g) (u : P) : dir u f z = dir u g z :=
  DFunLike.congr_fun h.fderiv_eq u

private lemma dir2_eval (f : P → E) (u v z : P) (hf : ContDiffAt ℝ 2 f z) :
    dir v (dir u f) z = fderiv ℝ (fderiv ℝ f) z v u := by
  unfold dir
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
    (differentiableAt_const _)]
  simp

/-- Bounds on coefficient fields are tested in fixed unit spatial directions.
They do not involve derivatives of the unknown augmented state. -/
structure CoefficientBounds (f : P → E) (S : Set P) (K : ℝ) : Prop where
  smooth : ∀ z ∈ S, ContDiffAt ℝ 2 f z
  value : ∀ z ∈ S, ‖f z‖ ≤ K
  first : ∀ z ∈ S, ∀ v : P, ‖v‖=1 → ‖dir v f z‖ ≤ K
  second : ∀ z ∈ S, ∀ v w : P, ‖v‖=1 → ‖w‖=1 → ‖dir w (dir v f) z‖ ≤ K

/-- A normalized augmented first-order linear system on an open quotient
patch, written one fixed unit direction at a time. -/
structure Prolonged (Z : P → E) (S : Set P) (K : ℝ) where
  coeff : P → P → E →L[ℝ] E
  force : P → P → E
  coeff_bound : ∀ u, ‖u‖=1 → CoefficientBounds (coeff u) S K
  force_bound : ∀ u, ‖u‖=1 → CoefficientBounds (force u) S K
  law : ∀ z ∈ S, ∀ u, ‖u‖=1 → dir u Z z = coeff u z (Z z)+force u z

private lemma eval_add_bound (A : E →L[ℝ] F) (x : E) (f : F) {K B : ℝ}
    (hA : ‖A‖≤K) (hx : ‖x‖≤B) (hf : ‖f‖≤K) :
    ‖A x+f‖ ≤ K*B+K :=
  (norm_add_le ..).trans (add_le_add ((A.le_opNorm x).trans
    (mul_le_mul hA hx (norm_nonneg _) ((norm_nonneg _).trans hA))) hf)

private lemma derivatives_of_law (Z : P → E) (S : Set P) (op : IsOpen S) (K : ℝ)
    (sys : Prolonged Z S K) (smooth : ∀ z ∈ S, ContDiffAt ℝ 3 Z z)
    (u v w : P) (hu : ‖u‖=1) {z : P} (hz : z ∈ S) :
    let A := sys.coeff u
    let f := sys.force u
    dir v (dir u Z) z = dir v A z (Z z)+ A z (dir v Z z) + dir v f z ∧
    dir w (dir v (dir u Z)) z = dir w (dir v A) z (Z z) + dir v A z (dir w Z z) +
      (dir w A z (dir v Z z) + A z (dir w (dir v Z) z)) + dir w (dir v f) z := by
  let A := sys.coeff u
  let f := sys.force u
  have dA (x) (hx : x ∈ S) := ((sys.coeff_bound u hu).smooth x hx).differentiableAt (by norm_num)
  have df (x) (hx : x ∈ S) := ((sys.force_bound u hu).smooth x hx).differentiableAt (by norm_num)
  have dZ (x) (hx : x ∈ S) := (smooth x hx).differentiableAt (by norm_num)
  have first (x) (hx : x ∈ S) :
      dir v (dir u Z) x = dir v A x (Z x)+A x (dir v Z x)+dir v f x := by
    have eq : dir u Z =ᶠ[𝓝 x] fun y => A y (Z y)+f y :=
      Filter.mem_of_superset (op.mem_nhds hx) fun y hy => sys.law y hy u hu
    rw [dir_eq eq,dir_add _ _ _ _ ((dA x hx).clm_apply (dZ x hx)) (df x hx),dir_apply _ _ _ _ (dA x hx) (dZ x hx)]
  refine ⟨first z hz,?_⟩
  have eq : dir v (dir u Z) =ᶠ[𝓝 z] fun y => dir v A y (Z y)+A y (dir v Z y)+dir v f y :=
    Filter.mem_of_superset (op.mem_nhds hz) fun y hy => first y hy
  have dAv := (dir_smooth (n := 1) ((sys.coeff_bound u hu).smooth z hz) v).differentiableAt le_rfl
  have dfv := (dir_smooth (n := 1) ((sys.force_bound u hu).smooth z hz) v).differentiableAt le_rfl
  have dZv := (dir_smooth (n := 2) (smooth z hz) v).differentiableAt (by norm_num)
  rw [dir_eq eq,dir_add _ _ _ _ ((dAv.clm_apply (dZ z hz)).add ((dA z hz).clm_apply dZv)) dfv,
    dir_add _ _ _ _ (dAv.clm_apply (dZ z hz)) ((dA z hz).clm_apply dZv),
    dir_apply _ _ _ _ dAv (dZ z hz),dir_apply _ _ _ _ (dA z hz) dZv]

/-- On the compact subball, Grönwall bounds the state and differentiating its
system twice bounds all fixed-direction derivatives through order three. The
constants depend only on the common coefficient/base bound and the radius. -/
theorem prolonged_derivatives (Z : P → E) (p : P) (R K : ℝ) (S : Set P) (op : IsOpen S)
    (inside : closedBall p R ⊆ S) (hK : 0≤K) (base : ‖Z p‖≤K)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 3 Z z) (sys : Prolonged Z S K) :
    let B₀ := (K+1)*Real.exp (K*R)
    let B₁ := K*B₀+K
    let B₂ := K*B₀+K*B₁+K
    let B₃ := K*B₀+2*K*B₁+K*B₂+K
    ∀ z ∈ closedBall p R, ‖Z z‖≤B₀ ∧
      (∀ u, ‖u‖=1 → ‖dir u Z z‖≤B₁) ∧
      (∀ u v, ‖u‖=1 → ‖v‖=1 → ‖dir v (dir u Z) z‖≤B₂) ∧
      ∀ u v w, ‖u‖=1 → ‖v‖=1 → ‖w‖=1 → ‖dir w (dir v (dir u Z)) z‖≤B₃ := by
  let B₀ := (K+1)*Real.exp (K*R)
  let B₁ := K*B₀+K
  let B₂ := K*B₀+K*B₁+K
  have unit (z) (hz : z ∈ S) (u) (hu : ‖u‖=1) : ‖dir u Z z‖≤ K*‖Z z‖+K := by
    rw [sys.law z hz u hu]
    exact eval_add_bound _ _ _ ((sys.coeff_bound u hu).value z hz) le_rfl ((sys.force_bound u hu).value z hz)
  have law (z) (hz : z ∈ closedBall p R) (u : P) : ‖fderiv ℝ Z z u‖≤K*‖u‖*(‖Z z‖+1) := by
    have est : ‖fderiv ℝ Z z‖≤K*‖Z z‖+K :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (unit z (inside hz))
    calc
      _ ≤ (K*‖Z z‖+K)*‖u‖ := (fderiv ℝ Z z).le_of_opNorm_le est u
      _ = _ := by ring
  dsimp only
  intro z hz
  have zero : ‖Z z‖ ≤ B₀ := (prolonged_bound Z p R K 1 hK zero_le_one
    (fun y hy => (smooth y (inside hy)).differentiableAt (by norm_num)) law hz).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right base 1) (Real.exp_pos _).le)
  have one (u) (hu : ‖u‖=1) : ‖dir u Z z‖≤B₁ :=
    (unit z (inside hz) u hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left zero hK) _)
  have term (T : E →L[ℝ] E) (a : E) (B : ℝ) (ht : ‖T‖≤K) (ha : ‖a‖≤B) : ‖T a‖≤K*B :=
    (T.le_opNorm _).trans (mul_le_mul ht ha (norm_nonneg _) hK)
  have two (u v) (hu : ‖u‖=1) (hv : ‖v‖=1) : ‖dir v (dir u Z) z‖≤B₂ := by
    rw [(derivatives_of_law Z S op K sys smooth u v v hu (inside hz)).1]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
      (term _ _ _ ((sys.coeff_bound u hu).first z (inside hz) v hv) zero)
      (term _ _ _ ((sys.coeff_bound u hu).value z (inside hz)) (one v hv))))
      ((sys.force_bound u hu).first z (inside hz) v hv))
  refine ⟨zero,one,two,?_⟩
  intro u v w hu hv hw
  rw [(derivatives_of_law Z S op K sys smooth u v w hu (inside hz)).2]
  have A := sys.coeff_bound u hu
  have f := sys.force_bound u hu
  have sum (a b : E) {x y : ℝ} (ha : ‖a‖≤x) (hb : ‖b‖≤y) : ‖a+b‖≤x+y :=
    (norm_add_le ..).trans (add_le_add ha hb)
  apply (sum _ _ (sum _ _ (sum _ _ (term _ _ _ (A.second z (inside hz) v w hv hw) zero)
    (term _ _ _ (A.first z (inside hz) v hv) (one w hw))) (sum _ _
    (term _ _ _ (A.first z (inside hz) w hw) (one v hv)) (term _ _ _ (A.value z (inside hz)) (two v w hv hw))))
    (f.second z (inside hz) v w hv hw)).trans
  dsimp [B₂,B₁,B₀]; linarith

private lemma dir_fixed {A : P → E →L[ℝ] F} {z : P} (h : DifferentiableAt ℝ A z) (u : P) (a : E) :
    dir u (fun x => A x a) z = dir u A z a := by
  simp [dir,fderiv_clm_apply h (differentiableAt_const a)]

private lemma scale_bound (T : E →L[ℝ] F) {B : ℝ} (pos : 0≤B) (h : ∀ u, ‖u‖=1 → ‖T u‖≤B) (u : E) :
    ‖T u‖≤B*‖u‖ := T.le_of_opNorm_le (ContinuousLinearMap.opNorm_le_of_unit_norm pos h) u

/-- The state consists of the two phase components and the free scalar. This
projection turns coefficient estimates into all normalized phase bounds used
by Arzelà–Ascoli. The open patch permits differentiation at the closed subball. -/
theorem projected_jet_bounds (Z : P → P × ℝ) (p : P) (R K : ℝ) (S : Set P) (op : IsOpen S)
    (hR : 0≤R) (inside : closedBall p R ⊆ S) (hK : 0≤K) (base : ‖Z p‖≤K)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 3 Z z) (sys : Prolonged Z S K) :
    let B₀ := (K+1)*Real.exp (K*R)
    let B₁ := K*B₀+K
    let B₂ := K*B₀+K*B₁+K
    let B₃ := K*B₀+2*K*B₁+K*B₂+K
    let B := B₀+B₁+B₂+B₃
    JetBounds (fun x => (Z x).1) p R B (Real.toNNReal B) := by
  let B₀ := (K+1)*Real.exp (K*R)
  let B₁ := K*B₀+K
  let B₂ := K*B₀+K*B₁+K
  let B₃ := K*B₀+2*K*B₁+K*B₂+K
  let B := B₀+B₁+B₂+B₃
  have h0 : 0≤B₀ := by dsimp [B₀]; positivity
  have h1 : 0≤B₁ := by dsimp [B₁]; positivity
  have h2 : 0≤B₂ := by dsimp [B₂]; positivity
  have h3 : 0≤B₃ := by dsimp [B₃]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  let f := fun x => (Z x).1
  have est := prolonged_derivatives Z p R K S op inside hK base smooth sys
  have pr (y : P × ℝ) : ‖y.1‖≤‖y‖ := le_max_left _ _
  have split (g : P → P × ℝ) (u y : P) (dg : DifferentiableAt ℝ g y) :
      dir u (fun x => (g x).1) y = (dir u g y).1 := by
    exact DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ P ℝ).hasFDerivAt.comp y dg.hasFDerivAt).fderiv u
  have sf (y) (hy : y ∈ S) : ContDiffAt ℝ 3 f y := (smooth y hy).fst
  have first (u y : P) (hy : y ∈ S) : dir u f y=(dir u Z y).1 :=
    split Z u y ((smooth y hy).differentiableAt (by norm_num))
  have second (u v y : P) (hy : y ∈ S) : dir v (dir u f) y=(dir v (dir u Z) y).1 := by
    have eq : dir u f =ᶠ[𝓝 y] fun x => (dir u Z x).1 :=
      Filter.mem_of_superset (op.mem_nhds hy) (first u)
    exact (dir_eq eq v).trans (split _ v y ((dir_smooth (n := 2) (smooth y hy) u).differentiableAt (by norm_num)))
  have third (u v w y : P) (hy : y ∈ S) : dir w (dir v (dir u f)) y=(dir w (dir v (dir u Z)) y).1 := by
    have eq : dir v (dir u f) =ᶠ[𝓝 y] fun x => (dir v (dir u Z) x).1 :=
      Filter.mem_of_superset (op.mem_nhds hy) (second u v)
    exact (dir_eq eq w).trans (split _ w y ((dir_smooth (n := 1)
      (dir_smooth (n := 2) (smooth y hy) u) v).differentiableAt le_rfl))
  have f1 (z) (hz : z ∈ closedBall p R) : ‖D f z‖≤B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro u hu
    change ‖dir u f z‖≤B
    rw [first _ _ (inside hz)]
    exact (pr _).trans (((est z hz).2.1 u hu).trans (by change B₁≤B; dsimp [B]; linarith))
  have f2 (z) (hz : z ∈ closedBall p R) : ‖DD f z‖≤B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro v hv; apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
    intro u hu
    change ‖fderiv ℝ (fderiv ℝ f) z v u‖≤B
    rw [← dir2_eval f u v z ((sf z (inside hz)).of_le (by decide)),second _ _ _ (inside hz)]
    exact (pr _).trans (((est z hz).2.2.1 u v hu hv).trans (by change B₂≤B; dsimp [B]; linarith))
  change JetBounds f p R B B.toNNReal
  have hp := mem_closedBall_self (x := p) hR
  refine ⟨(pr _).trans (((est p hp).1).trans (by change B₀≤B; dsimp [B]; linarith)),f1 p hp,f2 p hp,
    fun z hz => sf z (inside hz),fun z hz => (by exact_mod_cast (show ‖D f z‖≤(B.toNNReal:ℝ) by simpa [hB] using f1 z hz)),
    fun z hz => (by exact_mod_cast (show ‖DD f z‖≤(B.toNNReal:ℝ) by simpa [hB] using f2 z hz)),?_⟩
  intro z hz w
  rw [Real.coe_toNNReal B hB]
  refine scale_bound (E := P) (F := DDP) (fderiv ℝ (DD f) z) hB ?_ w
  intro t ht; apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
  intro v hv; apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
  intro u hu
  have near : dir v (dir u f) =ᶠ[𝓝 z] fun x => DD f x v u :=
    Filter.mem_of_superset (op.mem_nhds (inside hz)) (fun y hy => dir2_eval f u v y ((sf y hy).of_le (by decide)))
  have dD := ((sf z (inside hz)).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have dDD : DifferentiableAt ℝ (DD f) z := dD.differentiableAt le_rfl
  have recognize : dir t (dir v (dir u f)) z = fderiv ℝ (DD f) z t v u := by
    rw [dir_eq near,dir_fixed (dDD.clm_apply (differentiableAt_const v)) _ u,dir_fixed dDD _ v]; rfl
  rw [← recognize,third _ _ _ _ (inside hz)]
  exact (pr _).trans (((est z hz).2.2.2 u v t hu hv ht).trans (by change B₃≤B; dsimp [B]; linarith))

end
end Ericksen.Phase
