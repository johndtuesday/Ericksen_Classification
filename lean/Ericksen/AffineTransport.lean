import Ericksen.KernelCurve
import Ericksen.GermUniqueness

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility
open scoped ContDiff

/-- The unique coefficients of a Cartesian vector in a constant orthogonal ruler. -/
def rulerCoords (d : Vec 3) (b : Fin 3 → V) (w : V) (i : Fin 3) :=
  (∑ a, w a * b i a) / d i

theorem ruler_expansion (d : Vec 3) (b : Fin 3 → V) (metric : gram b d)
    (units : ∀ i, d i ≠ 0) (w : V) : ∑ i, rulerCoords d b w i • b i = w := by
  apply sub_eq_zero.mp
  apply (basis_tests metric units).2
  intro k
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    dot_combination metric,rulerCoords,div_mul_cancel₀ _ (units k),sub_self]

def affineField (A : V →L[ℝ] V) (b : V) (z : V) : V := A z + b

/-- Failure of the affine candidate to have the prescribed derivative along f. -/
def frameError (A : V →L[ℝ] V) (b : V) (γ : ℝ) (f : V → V) (y : V) : V :=
  A (f y) - fderiv ℝ f y (affineField A b y) - γ • f y

theorem affineField_hasFDerivAt (A : V →L[ℝ] V) (b y : V) :
    HasFDerivAt (affineField A b) A y := A.hasFDerivAt.add_const b

/-- Commutation with an affine Cartesian field differentiated once in the physical frame. -/
theorem frameError_derivative (A : V →L[ℝ] V) (b : V) (γ : ℝ) (u f : V → V) (y : V)
    (du : DifferentiableAt ℝ u y) (sf : ContDiffAt ℝ ∞ f y) :
    fderiv ℝ (frameError A b γ f) y (u y) =
      frameError A b γ (fun z => fderiv ℝ f z (u z)) y -
      γ • fderiv ℝ f y (u y) - fderiv ℝ f y (frameError A b γ u y) := by
  let Y := affineField A b
  have df := sf.differentiableAt (by simp)
  have dq := (sf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have err := (((A.hasFDerivAt.comp y df.hasFDerivAt).sub
    (dq.hasFDerivAt.clm_apply (affineField_hasFDerivAt A b y))).sub (df.hasFDerivAt.const_smul γ)).fderiv
  have dev := (dq.hasFDerivAt.clm_apply du.hasFDerivAt).fderiv
  have sym := sf.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]
                                       exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    (u y) (Y y)
  unfold frameError
  rw [show fderiv ℝ (fun y => A (f y) - (fderiv ℝ f y) (affineField A b y) - γ • f y) y = _ from err,dev]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul]
  change _ - (_ + fderiv ℝ (fderiv ℝ f) y (u y) (Y y)) - _ = _
  rw [sym]
  abel

def bracketProjection : Vec 17 →L[ℝ] Vec 9 := ContinuousLinearMap.pi fun j =>
  ContinuousLinearMap.proj (into17 (into15 j))

private theorem low_state (e : Fin 3 → V → V) (x : V → Vec 9) (z : V) :
    bracketProjection (state17 e x z) = x z := by
  ext j; simp [bracketProjection,state17,state15,into17,into15]

abbrev Discrepancy := Vec 17 × (Fin 3 → V)

def discrepancy (e : Fin 3 → V → V) (S : V → Vec 17) (A : V →L[ℝ] V) (b : V) (γ : ℝ)
    (z : V) : Discrepancy := (reading S γ z (affineField A b z),fun i => frameError A b γ (e i) z)

/-- The Cartesian derivative of the physical frame in its constant Gram ruler. -/
def frameConnection (P : Set V) (e : Fin 3 → V → V) (x : V → Vec 9) (d : Vec 3) : Prop :=
  ∀ y ∈ P, ∀ i k, fderiv ℝ (e k) y (e i y) = ∑ a, gamma d (x y) i k a • e a y

/-- Homogeneous right-hand side for the 17 state discrepancies and the three Cartesian
frame discrepancies. Its coefficients depend on measured data and the frame. -/
def errorRhs (d : Vec 3) (e : Fin 3 → V → V) (S : V → Vec 17) (i : Fin 3) (y : V)
    (m : Discrepancy) : Discrepancy :=
  (fderiv ℝ (determining d i) (S y) m.1 + fderiv ℝ S y (m.2 i),
  fun k => (∑ a, (connectionForm d i k a (bracketProjection (S y)) • m.2 a -
    connectionForm d i k a (bracketProjection m.1) • e a y)) - fderiv ℝ (e k) y (m.2 i))

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

private lemma low_euler (s : Vec 17) : bracketProjection (euler s) = bracketProjection s := by
  ext j; simp [bracketProjection,euler,weight,into17,into15]

private lemma low_reading (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (v : V) (γ : ℝ) :
    bracketProjection (reading (state17 e x) γ y v) = fderiv ℝ x y v + γ • x y := by
  have hs := (h.state_smooth hy).differentiableAt (by simp)
  have id : bracketProjection ∘ state17 e x = x := funext (low_state e x)
  have eq := (bracketProjection.hasFDerivAt.comp y hs.hasFDerivAt).fderiv
  rw [id] at eq
  simp [reading,low_euler,low_state,eq]

private lemma frame_error_row (h : SmoothSystem P e x d) (cn : frameConnection P e x d)
    {y : V} (hy : y ∈ P) (A : V →L[ℝ] V) (b : V) (γ : ℝ) (i k : Fin 3) :
    fderiv ℝ (frameError A b γ (e k)) y (e i y) =
      (errorRhs d e (state17 e x) i y (discrepancy e (state17 e x) A b γ y)).2 k := by
  let Y := affineField A b
  let C := connectionForm d i k
  let B := fun z => fderiv ℝ (e k) z (e i z)
  have loc : B =ᶠ[𝓝 y] fun z => ∑ a, C a (x z) • e a z := by
    filter_upwards [h.op.mem_nhds hy] with z hz using by simpa [B,C,connectionForm_apply] using cn z hz i k
  have eqB : B y = _ := loc.self_of_nhds
  have dx : DifferentiableAt ℝ x y := differentiableAt_pi.mpr fun j => (h.hx y hy j).differentiableAt (by simp)
  have deriv := HasFDerivAt.sum (u := Finset.univ) fun a _ =>
    (((C a).hasFDerivAt.comp y dx.hasFDerivAt).smul ((h.he y hy a).differentiableAt (by simp)).hasFDerivAt)
  rw [frameError_derivative A b γ (e i) (e k) y ((h.he y hy i).differentiableAt (by simp)) (h.he y hy k)]
  change (A (B y) - fderiv ℝ B y (Y y) - γ • B y) - γ • B y - _ = _
  have dB := deriv.fderiv
  simp only [Function.comp_apply] at dB
  rw [eqB,loc.fderiv_eq,dB]
  simp only [errorRhs,discrepancy,low_reading h hy,low_state,map_add,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,frameError,
    Finset.smul_sum,smul_sub,add_smul,smul_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  change _ = _ - fderiv ℝ (e k) y (A (e i y) - fderiv ℝ (e i) y (Y y) - γ • e i y)
  have scale (c : ℝ) (w : V) : (γ • c) • w = c • (γ • w) := by rw [smul_eq_mul,mul_comm,mul_smul]
  simp only [map_sub,map_smul,← smul_smul,smul_comm γ,C,Y,scale]
  abel

theorem discrepancy_differentiable (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P)
    (A : V →L[ℝ] V) (b : V) (γ : ℝ) :
    DifferentiableAt ℝ (discrepancy e (state17 e x) A b γ) y := by
  let Y := affineField A b
  have sy : ContDiffAt ℝ ∞ Y y := A.contDiff.contDiffAt.add contDiffAt_const
  have s := h.state_smooth hy
  have eu : ContDiffAt ℝ ∞ (fun z => euler (state17 e x z)) y := contDiffAt_pi.mpr fun j =>
    contDiffAt_const.mul (contDiffAt_pi.mp s j)
  apply DifferentiableAt.prodMk
  · exact ((((s.fderiv_right (m := ∞) (by simp)).clm_apply sy).add (contDiffAt_const.smul eu))).differentiableAt (by simp)
  · apply differentiableAt_pi.mpr
    intro k
    have sk := h.he y hy k
    exact (((A.contDiff.contDiffAt.comp y sk).sub
      ((sk.fderiv_right (m := ∞) (by simp)).clm_apply sy)).sub (contDiffAt_const.smul sk)).differentiableAt (by simp)

/-- The two discrepancies satisfy the closed homogeneous linear system for
each frame direction, without assuming either discrepancy vanishes nearby. -/
theorem discrepancy_direction (h : SmoothSystem P e x d) (cn : frameConnection P e x d)
    {y : V} (hy : y ∈ P) (A : V →L[ℝ] V) (b : V) (γ : ℝ) (i : Fin 3) :
    let Z := discrepancy e (state17 e x) A b γ
    fderiv ℝ Z y (e i y) = errorRhs d e (state17 e x) i y (Z y) := by
  let S := state17 e x
  let Z := discrepancy e S A b γ
  have dz : DifferentiableAt ℝ Z y := discrepancy_differentiable h hy A b γ
  apply Prod.ext
  · funext j
    have proj := ((ContinuousLinearMap.proj j : Vec 17 →L[ℝ] ℝ).hasFDerivAt.comp y dz.fst.hasFDerivAt).fderiv
    have proj2 := DFunLike.congr_fun proj (e i y)
    have hv := variation_defect h hy (affineField A b) (affineField_hasFDerivAt A b y).differentiableAt γ i j
    have br : bracket (e i) (affineField A b) y - γ • e i y = frameError A b γ (e i) y := by simp [bracket,frameError,(affineField_hasFDerivAt A b y).fderiv]
    rw [br] at hv
    have cj (T : V → Vec 17) (hd : DifferentiableAt ℝ T y) (u : V) :=
      DFunLike.congr_fun (hasFDerivAt_pi'.mp hd.hasFDerivAt j).fderiv u
    have df := DFunLike.congr_fun (hasFDerivAt_pi'.mp
      ((determining_smooth d i).differentiable (by simp) (S y)).hasFDerivAt j).fderiv (Z y).1
    have val := cj S ((h.state_smooth hy).differentiableAt (by simp)) ((Z y).2 i)
    have d1 := DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ (Vec 17) (Fin 3 → V)).hasFDerivAt.comp y dz.hasFDerivAt).fderiv (e i y)
    change (fderiv ℝ Z y (e i y)).1 j = _
    calc _ = fderiv ℝ (fun z => (Z z).1) y (e i y) j := congrArg (fun s : Vec 17 => s j) d1.symm
         _ = _ := proj2.symm
         _ = _ := hv.trans (congrArg₂ (·+·) df val)
  · funext k
    let pr := (ContinuousLinearMap.proj k : (Fin 3 → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ (Vec 17) (Fin 3 → V))
    have hp := DFunLike.congr_fun (pr.hasFDerivAt.comp y dz.hasFDerivAt).fderiv (e i y)
    exact hp.symm.trans (frame_error_row h cn hy A b γ i k)

end
end Ericksen.Frame
