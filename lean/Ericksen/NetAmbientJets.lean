import Ericksen.NetBracketIdeal
import Mathlib.Algebra.TrivSqZeroExt
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 1800000

/-- The single frame velocity evaluated over a coefficient ring. The first six
components use (F.1), and the last three use its signed commutator consequences. -/
def netVelocity {R : Type*} [CommRing R] (x : Fin 9 → R) (i : Fin 3) : Fin 9 → R :=
  let B := fun k : Fin 6 => x (Fin.castAdd 3 k)
  let Z := fun k : Fin 3 => x (Fin.natAdd 6 k)
  Fin.append (fun k => netBendRule B Z k i) (fun k => netAuxRule B Z k i)

/-- Every coefficient evaluation of the complex polynomial field is the same
ring expression. This also applies to evaluation with nilpotent coefficients. -/
theorem net_velocity_eval {R : Type*} [CommRing R] (g : ℂ →+* R) (x : Fin 9 → R)
    (i : Fin 3) (k : Fin 9) : eval₂Hom g x (netComplexField i k) = netVelocity x i k := by
  induction k using @Fin.addCases 6 3 with
  | left k =>
    simp only [netComplexField,netEvolutionFields,netVelocity,Fin.append_left]
    fin_cases k <;> fin_cases i <;> simp [netBendRule]
  | right k =>
    simp only [netComplexField,netEvolutionFields,netVelocity,Fin.append_right]
    fin_cases k <;> fin_cases i <;> simp [netAuxRule]

/-- The state paired with its velocity in a square-zero extension. -/
def netJet {R : Type*} [CommRing R] (i : Fin 3) (x : Fin 9 → R) (k : Fin 9) :
    TrivSqZeroExt R R := (x k, netVelocity x i k)

/-- Evaluating in the first jet computes the value and actual polynomial Lie
derivative simultaneously. Repeated applications differentiate in the ambient
nine variables before any slice equations are imposed. -/
theorem net_jet_evaluation {R : Type*} [CommRing R] (g : ℂ →+* R) (x : Fin 9 → R)
    (i : Fin 3) (p : MvPolynomial (Fin 9) ℂ) :
    let q := eval₂Hom ((TrivSqZeroExt.inlHom R R).comp g) (netJet i x) p
    q.fst = eval₂Hom g x p ∧ q.snd = eval₂Hom g x (netLie i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [netLie]
  | add p q hp hq => simp only [map_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,hp.1,hp.2,hq.1,hq.2,and_self]
  | mul_X p j hp =>
    simp only [map_mul,eval₂Hom_X',TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,
      netLie,Derivation.leibniz,mkDerivation_X,smul_eq_mul,op_smul_eq_smul,map_add,net_velocity_eval,
      hp.1,hp.2,netJet,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk]
    exact ⟨trivial,by ring⟩

/-- Numerical evaluation of an ambient coordinate commutator. The inner
velocities retain their transverse derivatives when x is on a slice. -/
def netResidualValue {R : Type*} [CommRing R] (x : Fin 9 → R) (i j : Fin 3) (l m k : Fin 9) : R :=
  (netVelocity (netJet i x) j k).snd - (netVelocity (netJet j x) i k).snd -
    x l*netVelocity x i k - x m*netVelocity x j k

/-- Agreement of the jet calculation with the defining complex polynomial residual. -/
theorem net_residual_evaluation {R : Type*} [CommRing R] (g : ℂ →+* R) (x : Fin 9 → R)
    (i j : Fin 3) (l m k : Fin 9) :
    eval₂Hom g x (netBracketResidual i j l m k) = netResidualValue x i j l m k := by
  simp only [netBracketResidual,map_sub,map_mul,eval₂Hom_X',net_velocity_eval,netResidualValue]
  rw [←(net_jet_evaluation g x i (netComplexField j k)).2,←(net_jet_evaluation g x j (netComplexField i k)).2]
  simp only [net_velocity_eval]

/-- Evaluation of the cubic Lie derivative in an arbitrary coefficient ring. -/
theorem net_cubic_lie_evaluation {R : Type*} [CommRing R] (g : ℂ →+* R) (x : Fin 9 → R) (i : Fin 3) :
    eval₂Hom g x (netLie i (netConeCubic X)) = (netConeCubic (netJet i x)).snd := by
  rw [←(net_jet_evaluation g x i (netConeCubic X)).2]
  simp [netConeCubic]
end
end Ericksen.OneTwist
