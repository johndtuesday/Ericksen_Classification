import AppendixJ.UnmixEval

/-!
The tactic only supplies syntax to sound. Definitional equality
checks that its two interpretations are the proposed complex expressions.
The kernel reduces the coefficient check for that particular pair.
-/
namespace Ericksen.AppendixJ.Unmixed.Check
open Lean Meta Elab Tactic
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private def numeral (e : Expr) : MetaM Nat := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isAppOf ``OfNat.ofNat then
    if let some n := e.getAppArgs[1]!.rawNatLit? then return n
  throwError "Expected a numeral in {e}"

private def reflect (a r z : Expr) : Nat → Expr → MetaM Expr
  | 0, e => throwError "Expression too deep at {e}"
  | fuel+1, raw => do
    let e := raw.consumeMData
    if e == a then return mkConst ``Form.a
    if e == r then return mkConst ``Form.r
    if e.isAppOf ``OfNat.ofNat then
      return mkApp (mkConst ``Form.num) (mkRawNatLit (← numeral e))
    if e.isApp && e.appFn! == z then
      return mkApp (mkConst ``Form.y) (mkRawNatLit (← numeral e.appArg!))
    let quote' := reflect a r z fuel
    if e.isAppOf ``Neg.neg then
      return mkApp (mkConst ``Form.neg) (← quote' e.appArg!)
    if e.isAppOf ``Inv.inv then
      for k in [``UnitKey.a,``UnitKey.r,``UnitKey.two,``UnitKey.four,
          ``UnitKey.unit,``UnitKey.left,``UnitKey.right] do
        if ← isDefEq e.appArg! (mkApp3 (mkConst ``UnitKey.atPoint) a r (mkConst k)) then
          return mkApp (mkConst ``Form.recip) (mkConst k)
      throwError "Unrecognized denominator in {e}"
    if e.isAppOf ``HPow.hPow then
      return mkApp2 (mkConst ``Form.pow) (← quote' e.appFn!.appArg!)
        (mkRawNatLit (← numeral e.appArg!))
    for (op,tag) in [(``HAdd.hAdd,``Form.add),(``HMul.hMul,``Form.mul),(``HSub.hSub,``Form.sub)] do
      if e.isAppOf op then
        return mkApp2 (mkConst tag) (← quote' e.appFn!.appArg!) (← quote' e.appArg!)
    throwError "Unexpected expression in second variation: {e} (head {e.getAppFn})"

elab "unmixed_ring " h:ident y:ident : tactic => withMainContext do
  let good ← elabTerm h none
  let ht := (← instantiateMVars (← inferType good)).consumeMData
  unless ht.isAppOf ``Regular do throwError "Expected the endpoint denominator conditions"
  let z ← elabTerm y none
  let g ← getMainGoal
  let some (_,lhs,rhs) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "Expected an equality"
  let quote' := reflect ht.appFn!.appArg! ht.appArg! z 2048
  let lemma' ← mkAppM ``sound #[good,z,← quote' lhs,← quote' rhs]
  -- Supply reflexivity at true. Kernel conversion checks the entire comparison.
  g.assign (mkApp lemma' (← mkEqRefl (mkConst ``Bool.true)))
  replaceMainGoal []

end Ericksen.AppendixJ.Unmixed.Check

