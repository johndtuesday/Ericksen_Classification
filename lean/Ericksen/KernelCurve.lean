import Ericksen.FrameMotion
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility
open scoped ContDiff NNReal

private def E : Vec 17 →L[ℝ] Vec 17 :=
  ContinuousLinearMap.pi fun j => (weight j : ℝ) • (ContinuousLinearMap.proj j : Vec 17 →L[ℝ] ℝ)

private lemma E_apply (s : Vec 17) : E s = euler s := rfl

/-- Intrinsic kernel condition in current Cartesian coordinates, at (point, velocity). -/
def reading (S : V → Vec 17) (γ : ℝ) (y v : V) : Vec 17 := fderiv ℝ S y v + γ • euler (S y)

/-- The lifted transport ODE in one of the physical frame directions, in Cartesian coordinates. -/
def liftField (e : V → V) (γ : ℝ) (p : V × V) : V × V :=
  (e p.1, fderiv ℝ e p.1 p.2 + γ • e p.1)

variable {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} {d : Vec 3}

private lemma state_direction (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (i : Fin 3) :
    fderiv ℝ (state17 e x) y (e i y) = determining d i (state17 e x y) := by
  funext j
  have eq := DFunLike.congr_fun (hasFDerivAt_pi'.mp
    ((h.state_smooth hy).differentiableAt (by simp)).hasFDerivAt j).fderiv (e i y)
  exact eq.symm.trans (h.follows_circuit y hy i j)

private lemma euler_direction (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (i : Fin 3) :
    fderiv ℝ (determining d i) (state17 e x y) (euler (state17 e x y)) =
      determining d i (state17 e x y) + E (determining d i (state17 e x y)) := by
  funext j
  have der := DFunLike.congr_fun (hasFDerivAt_pi'.mp
    ((determining_smooth d i).differentiable (by simp) (state17 e x y)).hasFDerivAt j).fderiv (euler (state17 e x y))
  rw [show (fderiv ℝ (determining d i) (state17 e x y)) (euler (state17 e x y)) j = _
    from der.symm,determining_euler h hy]
  simp [E_apply,euler,add_mul,add_comm]

set_option maxHeartbeats 900000 in
/-- Along an actual lifted frame trajectory the discrepancy satisfies a homogeneous
linear ODE, with the Jacobian of the polynomial determining field. -/
theorem reading_derivative (h : SmoothSystem P e x d) (i : Fin 3) (γ : ℝ)
    (p : ℝ → V × V) (t : ℝ) (hy : (p t).1 ∈ P)
    (dp : HasDerivAt p (liftField (e i) γ (p t)) t) :
    HasDerivAt (fun r => reading (state17 e x) γ (p r).1 (p r).2)
      (fderiv ℝ (determining d i) (state17 e x (p t).1)
        (reading (state17 e x) γ (p t).1 (p t).2)) t := by
  let S := state17 e x
  let y := (p t).1
  let v := (p t).2
  let F := determining d i
  let q := fderiv ℝ S y
  let H := fderiv ℝ (fderiv ℝ S) y
  let J := fderiv ℝ F (S y)
  have ss : ContDiffAt ℝ ∞ S y := h.state_smooth hy
  have ds := ss.differentiableAt (by simp)
  have dq := (ss.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have df := (determining_smooth d i).differentiable (by simp) (S y)
  have de := (h.he y hy i).differentiableAt (by simp)
  have eq : (fun z => fderiv ℝ S z (e i z)) =ᶠ[𝓝 y] F ∘ S :=
    Filter.mem_of_superset (h.op.mem_nhds hy) fun z hz => state_direction h hz i
  have diff := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_clm_apply dq de,fderiv_comp y df ds] at diff
  change q (fderiv ℝ (e i) y v) + H v (e i y) = J (q v) at diff
  have sym : H (e i y) v = H v (e i y) := ss.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) _ _
  have dy : HasDerivAt (fun r => (p r).1) (e i y) t := dp.fst
  have dv : HasDerivAt (fun r => (p r).2) (fderiv ℝ (e i) y v + γ • e i y) t := dp.snd
  have a := (dq.hasFDerivAt.comp_hasDerivAt t dy).clm_apply dv
  have b := (E.hasFDerivAt.comp_hasDerivAt t (ds.hasFDerivAt.comp_hasDerivAt t dy)).const_smul γ
  apply (a.add b).congr_deriv
  change H (e i y) v + q (fderiv ℝ (e i) y v + γ • e i y) + γ • E (q (e i y)) =
    J (q v + γ • euler (S y))
  rw [map_add,map_smul,map_add,map_smul,sym]
  have dir : q (e i y) = F (S y) := state_direction h hy i
  have eu : J (euler (S y)) = F (S y) + E (F (S y)) := euler_direction h hy i
  rw [dir,eu,smul_add,← diff]
  abel

/-- Every specified zero-discrepancy velocity and rate extend along a local
two-sided integral curve in each specified frame direction. -/
theorem kernel_curve (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (v : V) (γ : ℝ)
    (initial : reading (state17 e x) γ y v = 0) (i : Fin 3) :
    ∃ p : ℝ → V × V, p 0 = (y,v) ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      (p t).1 ∈ P ∧ HasDerivAt p (liftField (e i) γ (p t)) t ∧
      reading (state17 e x) γ (p t).1 (p t).2 = 0 := by
  let S := state17 e x
  let F := determining d i
  have sm : ContDiffAt ℝ 1 (liftField (e i) γ) (y,v) := by
    have a := (h.he y hy i).comp (y,v) contDiffAt_fst
    have b := ((h.he y hy i).fderiv_right (m := ∞) (by simp)).comp (y,v) contDiffAt_fst
    exact (a.prodMk ((b.clm_apply contDiffAt_snd).add (contDiffAt_const.smul a))).of_le (by simp)
  obtain ⟨p,base,ε,pos,dp⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt (0 : ℝ) sm
  have sol : ∀ᶠ t in 𝓝 0, HasDerivAt p (liftField (e i) γ (p t)) t :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) dp
  have cont := (mem_of_mem_nhds sol).continuousAt
  have hp : ∀ᶠ t in 𝓝 0, (p t).1 ∈ P := cont.fst.preimage_mem_nhds (by simpa [base] using h.op.mem_nhds hy)
  let m := fun t => reading S γ (p t).1 (p t).2
  let A := fun t => fderiv ℝ F (S (p t).1)
  have cs : ContinuousAt (fun r : ℝ => S (p r).1) 0 :=
    (h.state_smooth (by simpa [base] using hy : (p 0).1 ∈ P)).continuousAt.comp (f := fun r : ℝ => (p r).1) cont.fst
  have cm : ContinuousAt A 0 :=
    ((determining_smooth d i).fderiv_right (m := ∞) (by simp)).continuous.continuousAt.comp
      cs
  let K : ℝ≥0 := ‖A 0‖₊ + 1
  have bd : ∀ᶠ t in 𝓝 0, ‖A t‖₊ ≤ K := (cm.nnnorm.eventually_lt continuousAt_const
    (show ‖A 0‖₊ < K by simp [K])).mono fun _ ht => ht.le
  have uniq : m =ᶠ[𝓝 0] (fun _ => (0 : Vec 17)) := by
    apply ODE_solution_unique_of_eventually (v := fun t u => A t u) (s := fun _ => Set.univ)
      (K := K)
    · exact bd.mono fun t ht => ((A t).lipschitz.weaken ht).lipschitzOnWith
    · filter_upwards [hp,sol] with t ht st
      exact ⟨reading_derivative h i γ p t ht st,Set.mem_univ _⟩
    · exact Filter.Eventually.of_forall fun t => ⟨by simpa using (hasDerivAt_const t (0 : Vec 17)),Set.mem_univ _⟩
    · simpa [m,base,S] using initial
  exact ⟨p,base,by filter_upwards [hp,sol,uniq] with t ht st eq using ⟨ht,st,eq⟩⟩

end
end Ericksen.Frame
