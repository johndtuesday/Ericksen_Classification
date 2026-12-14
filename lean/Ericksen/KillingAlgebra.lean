import Ericksen.GeneratorForms
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Ericksen.Frame
noncomputable section
open Local Matrix Compatibility

/-- Cartesian spin and translation, in that order, with the usual
componentwise vector-space operations. -/
abbrev KillingData := V × V

def Generator.data (s : Generator 0) : KillingData := (s.spin,s.translation)

def KillingData.field (p : KillingData) (x : V) : V := crossProduct p.1 x+p.2

/-- The convention is Dq(p) − Dp(q), as for the manuscript's vector-field bracket. -/
def KillingData.commutator (p q : KillingData) : KillingData :=
  (crossProduct q.1 p.1,crossProduct q.1 p.2-crossProduct p.1 q.2)

def KillingData.generator (p : KillingData) : Generator 0 where
  translation := p.2
  rotation := (crossProduct p.1).toContinuousLinearMap
  skew v w := by
    change dotProduct (crossProduct p.1 v) w+dotProduct v (crossProduct p.1 w)=0
    rw [dotProduct_comm (crossProduct p.1 v),triple_product_permutation w p.1 v,
      triple_product_permutation v p.1 w,←cross_anticomm v w,dotProduct_neg]; abel

theorem KillingData.generator_field (p : KillingData) (x : V) : p.generator.field x=p.field x := by
  simp [Generator.field,KillingData.generator,KillingData.field]

theorem Generator.data_field (s : Generator 0) (x : V) : s.data.field x=s.field x := by
  simp [Generator.data,KillingData.field,Generator.field,s.rotation_eq_cross]

theorem KillingData.field_derivative (p : KillingData) (x : V) :
    HasFDerivAt p.field (crossProduct p.1).toContinuousLinearMap x :=
  (crossProduct p.1).toContinuousLinearMap.hasFDerivAt.add_const _

theorem KillingData.commutator_field (p q : KillingData) (x : V) :
    (p.commutator q).field x=bracket p.field q.field x := by
  simp only [bracket,(p.field_derivative x).fderiv,(q.field_derivative x).fderiv,
    KillingData.field,KillingData.commutator,LinearMap.coe_toContinuousLinearMap',map_add]
  rw [leibniz_cross q.1 p.1 x]; abel

/-- A real adjoint eigenvalue of a nonzero Euclidean Killing field must
vanish. The spin equation eliminates the rotation and the remaining
skew action eliminates the translation. -/
theorem KillingData.no_real_adjoint_eigenvalue (p q : KillingData) {a : ℝ} (nz : a≠0)
    (eq : p.commutator q=a • q) : q=0 := by
  have spin : crossProduct q.1 p.1=a • q.1 := congrArg Prod.fst eq
  have orth := dot_self_cross q.1 p.1
  rw [spin,dotProduct_smul,smul_eq_mul] at orth
  have zero := dotProduct_self_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left nz)
  have trans : crossProduct q.1 p.2-crossProduct p.1 q.2=a • q.2 := congrArg Prod.snd eq
  simp only [zero,LinearMap.map_zero₂,zero_sub] at trans
  have perp := dot_cross_self p.1 q.2
  have perp' : dotProduct q.2 (-crossProduct p.1 q.2)=0 := by rw [dotProduct_neg,perp,neg_zero]
  rw [trans,dotProduct_smul,smul_eq_mul] at perp'
  exact Prod.ext zero (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp perp').resolve_left nz))

/-- If the bracket stays in the span of two Euclidean Killing fields,
then they commute. No global action or closed orbit is assumed. -/
theorem KillingData.commute_of_bracket_in_span (p q : KillingData) (a b : ℝ)
    (eq : p.commutator q=a • p+b • q) : p.commutator q=0 := by
  let c := p.commutator q
  have pc : p.commutator c=b • c := by
    change p.commutator (p.commutator q)=_
    rw [eq]; apply Prod.ext
    · change crossProduct (a • p.1+b • q.1) p.1=b • crossProduct q.1 p.1
      simp [LinearMap.add_apply,LinearMap.smul_apply,cross_self]
    · change crossProduct (a • p.1+b • q.1) p.2-crossProduct p.1 (a • p.2+b • q.2)=
        b • (crossProduct q.1 p.2-crossProduct p.1 q.2)
      simp [LinearMap.add_apply,LinearMap.smul_apply,smul_sub]
  by_cases nb : b=0
  · have e : c=a • p := by simpa [c,nb] using eq
    by_cases na : a=0
    · simpa [c,na] using e
    have qc : q.commutator c=(-a) • c := by
      conv_lhs => rw [e]
      apply Prod.ext
      · change crossProduct (a • p.1) q.1=(-a) • crossProduct q.1 p.1
        simp only [map_smul,LinearMap.smul_apply,neg_smul]; rw [←cross_anticomm q.1 p.1,smul_neg]
      · change crossProduct (a • p.1) q.2-crossProduct q.1 (a • p.2)=
          (-a) • (crossProduct q.1 p.2-crossProduct p.1 q.2)
        simp [LinearMap.smul_apply,smul_sub]; abel
    exact q.no_real_adjoint_eigenvalue c (neg_ne_zero.mpr na) qc
  · exact p.no_real_adjoint_eigenvalue c nb pc

end
end Ericksen.Frame
