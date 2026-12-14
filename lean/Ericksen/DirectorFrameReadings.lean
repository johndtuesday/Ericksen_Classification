import Ericksen.VariableDirectorBracket
import Ericksen.SharedLeafReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- Evaluation of the invariant differential in any Cartesian direction. -/
theorem invariant_differential (u : V → ℝ) (x v : V) :
    fderiv ℝ u x v = dot (invariantGradient u x) v := by
  conv => lhs; arg 2; rw [← basis_sum v]
  simp [dot, invariantGradient, pd, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The measured gradient and director give an oriented orthogonal frame.
The tangent and normal area factors are both the squared gradient length. -/
theorem director_frame_metric {g m : V} (unit : dot m m = 1) (tangent : dot m g = 0) :
    let w := crossProduct g m
    dot m w = 0 ∧ dot g w = 0 ∧ dot w w = dot g g ∧ crossProduct m w = g := by
  intro w
  have norm : dot w w = dot g g * dot m m - dot m g ^ 2 := by
    simp [w, dot, cross_apply, Fin.sum_univ_three]; ring
  have area : crossProduct m w = dot m m • g - dot m g • m := by
    ext i; fin_cases i <;> simp [w, dot, cross_apply, Fin.sum_univ_three] <;> ring
  refine ⟨?_, ?_, by simpa [unit,tangent] using norm, by simpa [unit,tangent] using area⟩ <;>
    simp [w,dot,cross_apply,Fin.sum_univ_three] <;> ring

/-- Resolve an arbitrary vector in the physical director, its commuting
companion, and the regular invariant gradient. -/
theorem director_frame_resolve {g m : V} (regular : g ≠ 0)
    (unit : dot m m = 1) (tangent : dot m g = 0) (v : V) :
    let w := crossProduct g m
    v = dot m v • m + (dot w v / dot g g) • w + (dot g v / dot g g) • g := by
  intro w
  obtain ⟨mw,gw,ww,_⟩ := director_frame_metric unit tangent
  have swap (x y : V) : dot x y = dot y x := by simp only [dot,mul_comm]
  have nz : dot g g ≠ 0 := fun h => regular (dotProduct_self_eq_zero.mp h)
  let d : V := ![1,dot g g,dot g g]
  let b : Fin 3 → V := ![m,w,g]
  have metric : Ericksen.Frame.gram b d := by
    intro i j; change dot (b i) (b j) = _; fin_cases i <;> fin_cases j <;>
      simp [b,d,w,unit,tangent,mw,gw,ww,swap g m,swap (crossProduct g m) m,swap (crossProduct g m) g]
  have un : ∀ i,d i ≠ 0 := by intro i; fin_cases i <;> simp [d,nz]
  have e := (Ericksen.Frame.ruler_expansion d b metric un v).symm
  simpa [Ericksen.Frame.rulerCoords,Fin.sum_univ_three,b,d, dot, mul_comm] using e

/-- A one-form with constant evaluations on two commuting fields has zero
exterior derivative on the corresponding ordered pair. -/
theorem closed_on_commuting_pair {a : LeafForm} {m w : V → V} {x : V} {s t : ℝ}
    (da : DifferentiableAt ℝ a x) (dm : DifferentiableAt ℝ m x)
    (dw : DifferentiableAt ℝ w x)
    (cm : ∀ᶠ y in 𝓝 x, a y (m y) = s) (cw : ∀ᶠ y in 𝓝 x, a y (w y) = t)
    (commute : fderiv ℝ w x (m x) = fderiv ℝ m x (w x)) :
    leafExterior a x (m x) (w x) = 0 := by
  have rate {v : V → V} {c : ℝ} (dv : DifferentiableAt ℝ v x)
      (const : ∀ᶠ y in 𝓝 x,a y (v y)=c) (h : V) :
      a x (fderiv ℝ v x h) + fderiv ℝ a x h (v x) = 0 := by
    have eq : (fun y => a y (v y)) =ᶠ[𝓝 x] fun _ => c := const
    have dh := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) h
    rw [(da.hasFDerivAt.clm_apply dv.hasFDerivAt).fderiv, fderiv_const] at dh
    exact dh
  unfold leafExterior
  have p := rate dw cw (m x)
  rw [commute] at p
  linarith [rate dm cm (w x)]

/-- Closedness on the director pair implies closedness on every pair of
directions tangent to the invariant level. -/
theorem closed_on_invariant_plane {a : LeafForm} {g m x : V} (regular : g ≠ 0)
    (unit : dot m m = 1) (perp : dot m g = 0)
    (closed : leafExterior a x m (crossProduct g m) = 0)
    (v h : V) (tv : dot g v = 0) (th : dot g h = 0) : leafExterior a x v h = 0 := by
  let w := crossProduct g m
  have decom (b : V) (t : dot g b=0) :
      b = dot m b • m + (dot w b / dot g g) • w := by
    simpa [t,w] using director_frame_resolve regular unit perp b
  have vanish (i j k l : ℝ) : leafExterior a x (i • m+j • w) (k • m+l • w)=0 := by
    have e : fderiv ℝ a x m w=fderiv ℝ a x w m := sub_eq_zero.mp closed
    simp [leafExterior,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,e]
    ring
  simpa only [← decom v tv,← decom h th] using vanish (dot m v) (dot w v/dot g g) (dot m h) (dot w h/dot g g)

end
end Ericksen.Variable
