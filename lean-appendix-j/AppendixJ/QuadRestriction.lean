import AppendixJ.QuadEntries
import AppendixJ.QuadMotion

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u a : ℂ}

theorem restrict_zero {p : Poly 7} (h : ∀ y : F, y 5 = 0 → eval y p = 0) :
    p ∈ Ideal.span {X 5} := by
  let v : Fin 7 → Poly 7 := fun i => if i = 5 then 0 else X i
  have eq : bind₁ v p = 0 := by
    apply MvPolynomial.funext
    intro y
    have e : eval y (bind₁ v p) = eval (eval y ∘ v) p :=
      eval₂Hom_bind₁ (RingHom.id ℂ) y v p
    rw [e,map_zero]
    exact h _ (by simp [v])
  have near (i) : v i - X i ∈ Ideal.span {X 5} := by
    by_cases hi : i = 5
    · subst i
      simpa [v] using (Ideal.subset_span (show (X 5 : Poly 7) ∈ ({X 5} : Set (Poly 7)) by simp))
    · simp [v,hi]
  have r := polynomial_readings_congr _ v X near p
  rw [aeval_eq_bind₁,aeval_X_left,AlgHom.id_apply,eq,zero_sub,Ideal.neg_mem_iff] at r
  exact r

theorem eval_target (a m : ℂ) (y : F) (i : Fin 5) :
    eval y (C (multiples a i)*middle a m i) = target a m (y 1) (y 2) (y 4) (y 6) i := by
  fin_cases i <;> simp [middle,block,W,target]

def Entry (s u : ℝ) (a : ℂ) (i : Fin 5) :=
  ∃ g, agrees (tangent s u a) (corrected s u a 0 (five i)) 2 g ∧
    g - C (multiples a i)*middle a (gap s u) i ∈ Ideal.span {X 5}

theorem entry {s u : ℝ} {i : Fin 5} {q : (V) → ℂ} {f : (F) → ℂ}
    (h : Starts a (firstList (metric s u) (five i)) q) (e : Reads q f)
    (eq : ∀ Y K l t, f (start a (gap s u) Y K l t) = target a (gap s u) Y K l t i) :
    Entry s u a i := by
  obtain ⟨g,r,b⟩ := obtain_profile h
  refine ⟨g,r,restrict_zero fun y hy => ?_⟩
  rw [map_sub,b,e _ (on_cut hy),at_start,eval_target,eq,sub_self]

theorem read_mid (c : Chart s u a) :
    Reads (middleBase s u a) (mid a (gap s u)) := by
  intro z h
  exact (transfer (basic_read (gap s u) (Pivot.scale s u)) c.spec 3 0 (by decide)
    (motion0 (a:=a) c.spec) z h).trans (reduce0 a (gap s u) c.m (pr z))

end
end Ericksen.AppendixJ.Quadratic
