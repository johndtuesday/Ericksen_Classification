import Ericksen.CompatibilityCone

namespace Ericksen.Frame
noncomputable section
open scoped ContDiff
open Set Filter Topology MvPolynomial Local Compatibility

/-- The nine brackets, six selected derivatives, and two higher slots have weights 1, 2, 3. -/
def weight : Fin 17 → ℕ := Fin.append (Fin.append (fun _ : Fin 9 => 1) (fun _ : Fin 6 => 2))
  (fun _ : Fin 2 => 3)

def dilation (t : ℝ) (s : Vec 17) (j : Fin 17) := t ^ weight j * s j

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

private lemma jet_scale {n : ℕ} (t c : ℝ) (f : V → Vec n) (z : V)
    (h : ∀ j, DifferentiableAt ℝ (fun y => f y j) z) (s : Fin (3*n)) :
    jet (fun i y => t • e i y) (fun y => c • f y) z s = c*t * jet e f z s := by
  unfold jet along
  simp only [Pi.smul_apply,smul_eq_mul,fderiv_const_mul (h _) c,ContinuousLinearMap.smul_apply,
    map_smul,smul_eq_mul,mul_assoc,mul_left_comm]

private lemma row_scale {n : ℕ} (A : Row n) (t : ℝ) (v : Vec n) :
    row A (t • v) = t * row A v := by
  induction A with
  | nil => simp [row]
  | cons p rest ih => simp [row,ih]; ring

/-- Constant simultaneous scaling of the physical frame and its brackets preserves
the geometric first system, including both curvature and both pressure curls. -/
theorem SmoothSystem.scale (h : SmoothSystem P e x d) (t : ℝ) :
    SmoothSystem P (fun i y => t • e i y) (fun y => t • x y) d := by
  refine ⟨h.op,h.spec,fun y hy j => contDiffAt_const.mul (h.hx y hy j),
    fun y hy i => contDiffAt_const.smul (h.he y hy i),?_,?_⟩
  · intro y hy p
    have der (i) := fderiv_const_smul ((h.he y hy i).differentiableAt (by simp)) t
    unfold bracket
    simp only [der,ContinuousLinearMap.smul_apply,map_smul,← smul_sub]
    change t • t • bracket (e (lo p)) (e (hi p)) y = _
    rw [h.hb y hy p,Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [smul_smul,mul_assoc,mul_comm,mul_left_comm]
  · intro y hy
    have J : jet (fun i y => t • e i y) (fun y => t • x y) y = t^2 • jet e x y := by
      funext j
      simpa [pow_two] using jet_scale (e := e) t t x y
        (fun k => (h.hx y hy k).differentiableAt (by simp)) j
    rw [J,principal_eq d h.spec,rhs_quadratic]
    funext j
    rw [← congrFun (h.raw y hy) j,principal_eq d h.spec]
    exact row_scale _ _ _

private lemma q_smooth (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (j : Fin 6) :
    ContDiffAt ℝ ∞ (fun z => qValue e x z j) y :=
  jet_smooth x y (h.hx y hy) (h.he y hy) (qSlot j)

theorem SmoothSystem.state_smooth (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) :
    ContDiffAt ℝ ∞ (state17 e x) y := by
  apply contDiffAt_pi.mpr
  intro j
  induction j using @Fin.addCases 15 2
  · rename_i i
    induction i using @Fin.addCases 9 6
    · rename_i k; simpa [state17,state15] using h.hx y hy k
    · rename_i k; simpa [state17,state15] using q_smooth h hy k
  · rename_i k
    simpa [state17,tauValue] using jet_smooth (qValue e x) y (q_smooth h hy) (h.he y hy) (tSlot k)

theorem SmoothSystem.follows_circuit (h : SmoothSystem P e x d) :
    follows P (state17 e x) e (circuit d (geometricRhs d)) := by
  have le2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact state_follows ⟨h.op,h.spec,fun y hy j => (h.hx y hy j).of_le le2,
    fun _ hy j => (q_smooth h hy j).of_le le2,fun y hy i => (h.he y hy i).differentiableAt (by simp),
    h.hb, fun y hy => (principal_eq d h.spec _).symm.trans (h.raw y hy)⟩

/-- The weighted dilation is realized by measuring the scaled frame. The equality of
the six first derivative readings holds locally before one differentiates it again. -/
theorem state_scale (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (t : ℝ) :
    state17 (fun i z => t • e i z) (fun z => t • x z) y = dilation t (state17 e x y) := by
  let et := fun i z => t • e i z
  let xt := fun z => t • x z
  have q (z) (hz : z ∈ P) (j) : qValue et xt z j = t^2 * qValue e x z j := by
    simpa [et,xt,qValue,pow_two] using jet_scale (e := e) t t x z
      (fun k => (h.hx z hz k).differentiableAt (by simp)) (qSlot j)
  have tau (k) : tauValue et xt y k = t^3 * tauValue e x y k := by
    let ij := unpack (m := 3) (n := 6) (tSlot k)
    have loc : (fun z => qValue et xt z ij.2) =ᶠ[𝓝 y] (fun z => t^2 * qValue e x z ij.2) :=
      Filter.mem_of_superset (h.op.mem_nhds hy) fun z hz => q z hz ij.2
    change fderiv ℝ (fun z => qValue et xt z ij.2) y (t • e ij.1 y) = _
    rw [loc.fderiv_eq,fderiv_const_mul ((q_smooth h hy ij.2).differentiableAt (by simp)),
      ContinuousLinearMap.smul_apply,map_smul]
    change t^2 * (t * tauValue e x y k) = _
    ring
  funext j
  induction j using @Fin.addCases 15 2
  · rename_i i
    induction i using @Fin.addCases 9 6
    · simp [state17,state15,dilation,weight]
    · rename_i k; simpa only [state17,state15,dilation,weight,Fin.append_left,Fin.append_right] using q y hy k
  · rename_i k; simpa only [state17,dilation,weight,Fin.append_right] using tau k

/-- Every weighted scaling of every actual reading on the patch is a point of
the fixed-spectrum complex zero set. No conical-invariance hypothesis is required. -/
theorem scaled_compatibility (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (t : ℝ) (Q : MvPolynomial (Fin 17) ℂ) (hq : Q ∈ paperIdeal d) :
    eval (fun j => (dilation t (state17 e x y) j : ℂ)) Q = 0 := by
  rw [← state_scale h hy]
  have s := h.scale t
  exact geometric_compatibility s.op s.spec s.hx s.he s.hb s.raw hy Q (paperIdeal_le d hq)

end
end Ericksen.Frame
