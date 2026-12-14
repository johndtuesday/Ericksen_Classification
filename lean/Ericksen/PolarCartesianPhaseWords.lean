import Ericksen.PolarTiltHessianCap
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff
open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent

/-- A word in the two fixed Cartesian horizontal directions, outer derivative first. -/
def polePlaneWord : List (Fin 2) → (P → ℝ) → P → ℝ
  | [], f => f
  | a::w, f => dir (basisVector a) (polePlaneWord w f)

/-- The Cartesian derivative expressed on the log-radius and lifted-angle chart. -/
def poleLogPartial (a : Fin 2) (f : P → ℝ) (x : P) : ℝ :=
  poleUndoLog x (fun b => dir (basisVector b) f x) a

/-- Iterating the Cartesian differential in log coordinates differentiates the
inverse Jacobian coefficients at every successive step. -/
def poleLogWord : List (Fin 2) → (P → ℝ) → P → ℝ
  | [], f => f
  | a::w, f => poleLogPartial a (poleLogWord w f)

/-- The transformed Cartesian derivative depends only on the scalar germ. -/
theorem pole_log_partial_congr {f h : P → ℝ} {x : P} (germ : f =ᶠ[𝓝 x] h) (a : Fin 2) :
    poleLogPartial a f =ᶠ[𝓝 x] poleLogPartial a h := by
  filter_upwards [germ.eventuallyEq_nhds] with y hy
  simp only [poleLogPartial,dir,hy.fderiv_eq]

/-- An entire transformed differential word depends only on the scalar germ. -/
theorem pole_log_word_congr {f h : P → ℝ} {x : P} (germ : f =ᶠ[𝓝 x] h) (w : List (Fin 2)) :
    poleLogWord w f =ᶠ[𝓝 x] poleLogWord w h := by
  induction w with
  | nil => exact germ
  | cons a w ih => exact pole_log_partial_congr ih a

/-- A transformed Cartesian partial uses one derivative of the log-coordinate
family and preserves the remaining uniform jets on the same open ball. -/
theorem pole_log_partial_jets {I : Type} {f : I → P → ℝ} {p : P} {R : ℝ} {j : ℕ}
    (H : UniformJets (j+1) (ball p R) f) (a : Fin 2) :
    UniformJets j (ball p R) (fun n => poleLogPartial a (f n)) := by
  have pair := UniformJets.pi isOpen_ball (fun b => H.basisPartial b)
  exact (pole_undo_log_jets pair).map isOpen_ball (ContinuousLinearMap.proj a)

/-- A word of length m costs exactly m available derivative orders, with no
loss of patch and no restriction on the number of sheets in the family. -/
theorem pole_log_word_jets {I : Type} {f : I → P → ℝ} {p : P} {R : ℝ}
    (w : List (Fin 2)) (j : ℕ) (H : UniformJets (j+w.length) (ball p R) f) :
    UniformJets j (ball p R) (fun n => poleLogWord w (f n)) := by
  induction w generalizing j with
  | nil => exact H
  | cons a w ih => exact pole_log_partial_jets (ih (j+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H)) a

/-- Inverting the actual polar differential recovers a true Cartesian
partial of a rescaled scalar with the exact multiplicative radius. -/
theorem pole_log_partial_pull (a : Fin 2) (c r : ℝ) (f : P → ℝ) (x : P)
    (hf : DifferentiableAt ℝ f (r • planar 1 0 x)) :
    poleLogPartial a (fun y => c*f (r • planar 1 0 y)) x =
      (c*r)*dir (basisVector a) f (r • planar 1 0 x) := by
  let L := fderiv ℝ f (r • planar 1 0 x)
  have chain := (hf.hasFDerivAt.comp x ((Ericksen.Phase.planar_deriv 1 0 x).1.hasFDerivAt.const_smul r)).const_smul c
  have eq : (fun b => dir (basisVector b) (fun y => c*f (r • planar 1 0 y)) x) =
      (c*r) • poleLogCovector x (fun i => L (basisVector i)) := by
    funext b
    have cov := congrFun (pole_log_covector_linear x L 1) b
    simp only [one_mul] at cov
    change fderiv ℝ (fun y => c • f (r • planar 1 0 y)) x _ = (c*r)*poleLogCovector x _ b
    simp only [Function.comp_apply] at chain
    rw [chain.fderiv,cov]
    simp [L,dir,mul_assoc]
  unfold poleLogPartial
  rw [eq,pole_undo_log]
  rfl

/-- Finite smoothness of a scalar permits the remaining ordinary Cartesian
derivatives after any fixed ordered word. -/
theorem pole_plane_word_regular (w : List (Fin 2)) (j : ℕ) {f : P → ℝ} {x : P}
    (H : ContDiffAt ℝ (j+w.length : ℕ) f x) :
    ContDiffAt ℝ j (polePlaneWord w f) x := by
  induction w generalizing j with
  | nil => simpa using H
  | cons a w ih =>
    have reg := ih (j+1) (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H)
    exact (reg.fderiv_right (m:=j) (by simp)).clm_apply contDiffAt_const

/-- The log-coordinate word equals the genuine Cartesian word of the
physical scalar, multiplied by the initial normalization and r to the word length. -/
theorem pole_log_word_pull (w : List (Fin 2)) (c r : ℝ) (f : P → ℝ) (x : P)
    (hf : ContDiffAt ℝ w.length f (r • planar 1 0 x)) :
    poleLogWord w (fun y => c*f (r • planar 1 0 y)) x =
      (c*r^w.length)*polePlaneWord w f (r • planar 1 0 x) := by
  induction w generalizing x with
  | nil => simp [polePlaneWord,poleLogWord]
  | cons a w ih =>
    have ct := ((Ericksen.Phase.planar_deriv 1 0 x).1.continuousAt.const_smul r).tendsto
    have h1 : ContDiffAt ℝ (1+w.length : ℕ) f (r • planar 1 0 x) := by simpa [Nat.add_comm] using hf
    have h0 := hf.of_le (m:=(w.length:WithTop ℕ∞)) (by simp)
    have eq : poleLogWord w (fun y => c*f (r • planar 1 0 y)) =ᶠ[𝓝 x]
        fun y => (c*r^w.length)*polePlaneWord w f (r • planar 1 0 y) := by
      filter_upwards [ct.eventually (h0.eventually (by simp))] with y hy
      exact ih y hy
    rw [poleLogWord,(pole_log_partial_congr eq a).self_of_nhds,pole_log_partial_pull _ _ _ _ _
      ((pole_plane_word_regular w 1 h1).differentiableAt (by norm_num))]
    simp only [List.length_cons,pow_succ,polePlaneWord,mul_assoc]
end
end Ericksen.Plane.Dilation
