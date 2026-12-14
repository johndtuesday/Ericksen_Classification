import Ericksen.PhysicalNetAnalytic
import Ericksen.NetBendConnection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility
noncomputable section

/-- The ordinary-coordinate connection of an arbitrary constant-weight
development, as polynomials in the twelve determined net readings. -/
def netDevelopmentRates (A C : ℝ) (w : V) (i j k : Fin 3) : MvPolynomial (Fin 3 ⊕ Fin 9) ℝ :=
  let b (m : Fin 6) : MvPolynomial (Fin 3 ⊕ Fin 9) ℝ := MvPolynomial.C (netBendScales A C m)*X (Sum.inr (Fin.castAdd 3 m))
  X (Sum.inl i)*gamma w ![b 4,b 5,0,-b 2,0,-b 3,0,b 0,b 1] i j k

/-- Evaluation at the physical twelve-state gives the actual Koszul
coefficient multiplied by the length of the differentiating coordinate. -/
theorem net_development_rate_eval (L : Fin 3→V→ℝ) {A C : ℝ} (ha : A≠0) (hc : C≠0)
    (w : V) (y : V) (i j k : Fin 3) :
    eval (netCoordinateState L A C y) (netDevelopmentRates A C w i j k)=
      netLapse L i y*gamma w (netBracketSlots (netBends L y)) i j k := by
  let S:=netCoordinateState L A C y
  let b (m : Fin 6) : MvPolynomial (Fin 3 ⊕ Fin 9) ℝ := MvPolynomial.C (netBendScales A C m)*X (Sum.inr (Fin.castAdd 3 m))
  have restore (m : Fin 6) : eval S (b m)=netBends L y m := by
    have nz : netBendScales A C m≠0 := by
      fin_cases m; exact one_ne_zero; exact hc; exact one_ne_zero; exact ha; exact hc; exact ha
    simp only [b,map_mul,eval_C,eval_X,S,netCoordinateState,Sum.elim_inr,netNineState,Fin.append_left,normalizedNetBends]
    field_simp
  let slots : Fin 9→MvPolynomial (Fin 3 ⊕ Fin 9) ℝ := ![b 4,b 5,0,-b 2,0,-b 3,0,b 0,b 1]
  have hs (m : Fin 9) : eval S (slots m)=netBracketSlots (netBends L y) m := by
    fin_cases m <;> simp [slots,netBracketSlots,restore]
  have co (a b c : Fin 3) : eval S (Frame.coeff slots a b c)=Frame.coeff (netBracketSlots (netBends L y)) a b c := by
    fin_cases a <;> fin_cases b <;> simp [Frame.coeff,hs]
  change eval S (X (Sum.inl i)*gamma w slots i j k)=_
  simp only [map_mul,eval_X]
  apply congrArg (netLapse L i y * ·)
  simp [gamma,Algebra.smul_def,co]
end
end Ericksen.OneTwist
