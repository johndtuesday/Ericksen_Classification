import AppendixJ.FlashSystem

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Structural comparison avoids repeated unfolding of the same spatial
derivatives. No coefficient or algebraic simplification is used here. -/
private def equalForm : Form → Form → Bool :=
  Form.rec (motive := fun _ => Form → Bool)
    (fun i => fun | .c j => i == j | _ => false)
    (fun | .h => true | _ => false)
    (fun | .u => true | _ => false)
    (fun _ f => fun | .opp q => f q | _ => false)
    (fun _ _ f g => fun | .add p q => f p && g q | _ => false)
    (fun _ _ f g => fun | .sub p q => f p && g q | _ => false)
    (fun _ _ f g => fun | .mul p q => f p && g q | _ => false)
    (fun _ i f => fun | .pow q j => f q && i == j | _ => false)

private theorem equalForm_ok (p q : Form) (h : equalForm p q = true) : p = q := by
  induction p generalizing q <;> cases q <;> simp [equalForm] at h ⊢
  case c.c => exact h
  case opp.opp ih _ => exact ih _ h
  case pow.pow ih _ _ => exact ⟨ih _ h.1,h.2⟩
  all_goals
    rename_i ih jh _ _
    exact ⟨ih _ h.1,jh _ h.2⟩

def same : Expr → Expr → Bool :=
  Expr.rec (motive := fun _ => Expr → Bool)
    (fun i => fun | .x j => i == j | _ => false)
    (fun | .zero => true | _ => false)
    (fun _ _ f g => fun | .add p q => f p && g q | _ => false)
    (fun _ _ f g => fun | .mul p q => f p && g q | _ => false)
    (fun c _ f => fun | .scale d q => equalForm c.num d.num && c.exp == d.exp && f q | _ => false)
    (fun _ f => fun | .save q => f q | _ => false)

theorem same_ok (p q : Expr) (h : same p q = true) : p = q := by
  induction p generalizing q <;> cases q <;> simp [same] at h ⊢
  case x.x => exact h
  case save.save ih _ => exact ih _ h
  case scale.scale w _ ih v _ =>
    have eq : w = v := by
      cases w; cases v
      exact congrArg₂ Ratio.mk (equalForm_ok _ _ h.1.1) h.1.2
    exact ⟨eq,ih _ h.2⟩
  all_goals
    rename_i ih jh _ _
    exact ⟨ih _ h.1,jh _ h.2⟩

end
end Ericksen.AppendixJ.Collision
