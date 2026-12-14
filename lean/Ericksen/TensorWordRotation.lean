import Ericksen.CartesianWordCalculus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- The index accompanying angular differentiation of a cylindrical Cartesian slot. -/
def rotatedIndex (i : Fin 3) : Fin 3 := ![1,0,2] i

/-- Signed angular coefficient for a radial, angular or axial covariant slot. -/
def slotSign (i : Fin 3) : ℝ := ![-1,1,0] i

/-- Infinitesimal frame rotation on all derivative and tensor slots of a reading. -/
def turnWord : List (Fin 3) → Fin 3 → Fin 3 → (List (Fin 3) → Fin 3 → Fin 3 → ℝ) → ℝ
  | [],i,j,F => slotSign i*F [] (rotatedIndex i) j+slotSign j*F [] i (rotatedIndex j)
  | a::w,i,j,F => slotSign a*F (rotatedIndex a::w) i j+turnWord w i j (fun v => F (a::v))

/-- Only words of the same length enter the rotation term. -/
theorem turn_word_congr (w : List (Fin 3)) (i j : Fin 3) {F H : List (Fin 3) → Fin 3 → Fin 3 → ℝ}
    (eq : ∀ v,v.length=w.length → ∀ k l,F v k l=H v k l) : turnWord w i j F=turnWord w i j H := by
  induction w generalizing F H with
  | nil => simp only [turnWord,eq [] rfl]
  | cons a w ih =>
    simp only [turnWord]; rw [eq (rotatedIndex a::w) rfl i j]; congr 1
    exact ih fun v h k l => eq _ (by simp [h]) k l

/-- Rotation is homogeneous in all same-order readings. -/
theorem turn_word_scale (w : List (Fin 3)) (i j : Fin 3) (c : ℝ) (F : List (Fin 3) → Fin 3 → Fin 3 → ℝ) :
    turnWord w i j (fun v a b => c*F v a b)=c*turnWord w i j F := by
  induction w generalizing F with
  | nil => simp only [turnWord]; ring
  | cons a w ih =>
    simp only [turnWord]; rw [ih (fun v => F (a::v))]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Differentiability of the finite slot-rotation expression. -/
theorem turn_word_diff (w : List (Fin 3)) (i j : Fin 3) {F : List (Fin 3) → Fin 3 → Fin 3 → E → ℝ}
    {x : E} (reg : ∀ v a b,DifferentiableAt ℝ (F v a b) x) :
    DifferentiableAt ℝ (fun y => turnWord w i j (fun v a b => F v a b y)) x := by
  induction w generalizing F with
  | nil => exact ((reg ..).const_mul _).add ((reg ..).const_mul _)
  | cons a w ih => exact ((reg ..).const_mul _).add (ih (F:=fun v => F (a::v)) (fun _ => reg _))

/-- The finite rotation expression is analytic in an analytic family of readings. -/
theorem turn_word_analytic (w : List (Fin 3)) (i j : Fin 3) {F : List (Fin 3) → Fin 3 → Fin 3 → E → ℝ}
    {x : E} (reg : ∀ v a b,AnalyticAt ℝ (F v a b) x) :
    AnalyticAt ℝ (fun y => turnWord w i j (fun v a b => F v a b y)) x := by
  induction w generalizing F with
  | nil => exact (analyticAt_const.mul (reg ..)).add (analyticAt_const.mul (reg ..))
  | cons a w ih => exact (analyticAt_const.mul (reg ..)).add (ih (F:=fun v => F (a::v)) (fun _ => reg _))

/-- Differentiation of the slot-rotation expression acts on its readings. -/
theorem turn_word_derivative (w : List (Fin 3)) (i j : Fin 3) {F : List (Fin 3) → Fin 3 → Fin 3 → E → ℝ}
    {x : E} (reg : ∀ v a b,DifferentiableAt ℝ (F v a b) x) (v : E) :
    fderiv ℝ (fun y => turnWord w i j (fun q a b => F q a b y)) x v=
      turnWord w i j (fun q a b => fderiv ℝ (F q a b) x v) := by
  induction w generalizing F with
  | nil => exact DFunLike.congr_fun (((reg ..).hasFDerivAt.const_mul (slotSign i)).add
      ((reg ..).hasFDerivAt.const_mul (slotSign j))).fderiv v
  | cons a w ih =>
    let H := fun (q : List (Fin 3)) => F (a::q)
    have dh := turn_word_diff w i j (F:=H) (fun _ => reg _)
    change fderiv ℝ (fun y => slotSign a*F (rotatedIndex a::w) i j y+turnWord w i j (fun q k l => H q k l y)) x v=_
    rw [(((reg ..).hasFDerivAt.const_mul _).add dh.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply,ih (F:=H) (fun _ => reg _)]
    rfl

end
end Ericksen.Plane.CylinderModes
