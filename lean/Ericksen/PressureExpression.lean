import Ericksen.RankPressureRigidity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Polynomial
open scoped Polynomial

/-- Arithmetic expressions in two variables for clearing the two pressure residuals.
Coefficients can themselves be symbolic. -/
inductive PressureExpr (C : Type) where
  | const (c : C)
  | radial | reciprocal
  | plus (f g : PressureExpr C)
  | times (f g : PressureExpr C)
  | minus (f : PressureExpr C)

namespace PressureExpr
/-- Expression syntax for addition. -/
instance instAdd {C} : Add (PressureExpr C) := ⟨plus⟩
/-- Expression syntax for multiplication. -/
instance instMul {C} : Mul (PressureExpr C) := ⟨times⟩
/-- Expression syntax for negation. -/
instance instNeg {C} : Neg (PressureExpr C) := ⟨minus⟩
/-- Expression syntax for subtraction. -/
instance instSub {C} : Sub (PressureExpr C) := ⟨fun f g=>plus f (minus g)⟩
/-- Expression syntax for natural numerals. -/
instance instOfNat {C n} [OfNat C n] : OfNat (PressureExpr C) n := ⟨const (OfNat.ofNat n)⟩

/-- Interpret a pressure expression with a specified coefficient map and two arguments. -/
def read {C R : Type} [CommRing R] (c : C → R) (u z : R) : PressureExpr C → R
  | .const a=>c a | .radial=>u | .reciprocal=>z
  | .plus f g=>read c u z f+read c u z g
  | .times f g=>read c u z f*read c u z g
  | .minus f=> -read c u z f

/-- Evaluation of addition in the coefficient interpretation. -/
@[simp] theorem read_add {C R : Type} [CommRing R] (c : C → R) (u z : R) (f g : PressureExpr C) :
    read c u z (f+g)=(read c u z f)+(read c u z g):=rfl
/-- Evaluation of subtraction in the coefficient interpretation. -/
@[simp] theorem read_sub {C R : Type} [CommRing R] (c : C → R) (u z : R) (f g : PressureExpr C) :
    read c u z (f-g)=(read c u z f)-(read c u z g):= (sub_eq_add_neg ..).symm
/-- Evaluation of multiplication in the coefficient interpretation. -/
@[simp] theorem read_mul {C R : Type} [CommRing R] (c : C → R) (u z : R) (f g : PressureExpr C) :
    read c u z (f*g)=(read c u z f)*(read c u z g):=rfl
/-- Evaluation of negation in the coefficient interpretation. -/
@[simp] theorem read_neg {C R : Type} [CommRing R] (c : C → R) (u z : R) (f : PressureExpr C) :
    read c u z (-f)=-(read c u z f):=rfl
/-- Evaluation of natural numerals in the coefficient interpretation. -/
@[simp] theorem read_nat {C R : Type} [CommRing C] [CommRing R] (c : C → R) (u z : R) (n : ℕ) [OfNat C n] :
    read c u z (OfNat.ofNat n)=c (OfNat.ofNat n):=rfl

/-- Formal first partial derivative, with true selecting u and false selecting z. -/
def formalD {C : Type} [Zero C] [One C] (inU : Bool) : PressureExpr C → PressureExpr C
  | .const _=>0 | .radial=>if inU then 1 else 0 | .reciprocal=>if inU then 0 else 1
  | .plus f g=>formalD inU f + formalD inU g
  | .times f g=>formalD inU f*g+f*formalD inU g
  | .minus f=> -formalD inU f

/-- Interpretation of the formal partials gives the actual two real derivatives. -/
theorem partials_correct (f : PressureExpr ℝ) (u z : ℝ) :
    HasDerivAt (fun t=>read id t z f) (read id u z (formalD true f)) u ∧
    HasDerivAt (fun t=>read id u t f) (read id u z (formalD false f)) z := by
  induction f with
  | const a=> exact ⟨hasDerivAt_const ..,hasDerivAt_const ..⟩
  | radial=>exact ⟨hasDerivAt_id _,hasDerivAt_const ..⟩
  | reciprocal=>exact ⟨hasDerivAt_const ..,hasDerivAt_id _⟩
  | plus f g a b=>exact ⟨a.1.add b.1,a.2.add b.2⟩
  | times f g a b=>exact ⟨a.1.mul b.1,a.2.mul b.2⟩
  | minus f a=>exact ⟨a.1.neg,a.2.neg⟩

/-- The pressure expression as an ordinary bivariate polynomial with z outermost. -/
def polynomial (e : PressureExpr ℝ) : Polynomial (Polynomial ℝ) :=
  read (fun a=>Polynomial.C (Polynomial.C a)) (Polynomial.C Polynomial.X) Polynomial.X e

/-- Polynomial and real interpretations have the same value. -/
theorem polynomial_read (e : PressureExpr ℝ) (u z : ℝ) :
    ((polynomial e).map (Polynomial.evalRingHom u)).eval z=read id u z e := by
  induction e with
  | const a=>simp [polynomial,read]
  | radial=>simp [polynomial,read]
  | reciprocal=>simp [polynomial,read]
  | plus f g a b=>simpa [polynomial,read] using congrArg₂ (·+·) a b
  | times f g a b=>simpa [polynomial,read] using congrArg₂ (·*·) a b
  | minus f a=>simpa [polynomial,read] using congrArg Neg.neg a

/-- Vanishing on an open set in (u,s), with s nonzero, forces the entire
cleared polynomial in (u,1/s) to be zero. -/
theorem zero_of_reciprocal_patch (e : PressureExpr ℝ) {W : Set (ℝ × ℝ)}
    (op : IsOpen W) (ne : W.Nonempty) (nz : ∀ w∈W,w.2≠0)
    (van : ∀ w∈W,read id w.1 w.2⁻¹ e=0) : polynomial e=0 := by
  let A : Set (ℝ × ℝ):={v | v.2≠0 ∧ (v.1,v.2⁻¹)∈W}
  have oa : IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨h0,hW⟩
    exact (continuous_snd.continuousAt.eventually_ne h0).and
      ((continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.inv₀ h0)).tendsto (op.mem_nhds hW))
  obtain ⟨w,hw⟩:=ne
  apply rank_open_polynomial_zero _ oa ⟨(w.1,w.2⁻¹),inv_ne_zero (nz w hw),by simpa using hw⟩
  rintro v ⟨_,h⟩
  rw [polynomial_read];simpa using van (v.1,v.2⁻¹) h

end PressureExpr
end
end Ericksen.Plane.Dilation
