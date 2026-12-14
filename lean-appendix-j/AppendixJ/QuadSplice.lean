import AppendixJ.QuadRestriction
import AppendixJ.QuadSquare

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℝ} {a : ℂ}

/-- After the first six rows only the square on the next quotient
and the two equations on the plane remain to be supplied. -/
structure LastThree (s u : ℝ) (a : ℂ) (w : Fin 214 → Fin 7 → ℂ)
    (q : Fin 214 → Poly 7) : Prop where
  check : ∀ i : Fin 214, i = 51 ∨ i = 55 ∨ i = 178 →
    agrees (tangent s u a) (corrected s u a w i) 2 (q i)
  at51 : q 51 - C (nextFactor s u a)*L a^2 ∈ stageTwo
  at55 : q 55 - row55 s u a ∈ stageThree a
  at178 : q 178 - row178 s u a ∈ stageThree a

def known (i : Fin 214) := i = 156 ∨ i = 28 ∨ i = 41 ∨ i = 76 ∨ i = 109 ∨ i = 110

def trim (w : Fin 214 → Fin 7 → ℂ) (i : Fin 214) : Fin 7 → ℂ :=
  if i = 156 ∨ i = 28 ∨ i = 41 ∨ i = 76 ∨ i = 109 ∨ i = 110 then 0 else w i

theorem keep {i : Fin 214} (w : Fin 214 → Fin 7 → ℂ) (e : ¬ known i) :
    corrected s u a (trim w) i = corrected s u a w i := by
  unfold known at e
  simp only [corrected,trim,if_neg e]

theorem unchanged (w : Fin 214 → Fin 7 → ℂ) (b : Fin 6 → ℂ) (l n : ℂ) :
    combine (corrected s u a (trim w)) b l n = combine (corrected s u a w) b l n := by
  unfold combine
  rw [keep w (i:=55) (by unfold known; decide)]
  apply congrArg (fun x => x - (C l*X 2+C n*X 15)*corrected s u a w 55)
  apply Finset.sum_congr rfl
  intro i _
  rw [keep w (i:=cubicIndices i) (by fin_cases i <;> unfold known <;> decide)]

def insertRows (s u a : ℂ) (g : Fin 5 → Poly 7) (q : Fin 214 → Poly 7) (i : Fin 214) :=
  if i = 156 then C (firstFactor s u a)*X 5^2 else
  if i = 28 then g 0 else if i = 41 then g 1 else if i = 76 then g 2 else
  if i = 109 then g 3 else if i = 110 then g 4 else q i

theorem inserted (g : Fin 5 → Poly 7) (q : Fin 214 → Poly 7) (i : Fin 5) :
    insertRows s u a g q (five i) = g i := by fin_cases i <;> rfl

theorem splice (c : Chart s u a) (e : ∀ i, Entry s u a i)
    {w : Fin 214 → Fin 7 → ℂ} {q : Fin 214 → Poly 7} (r : LastThree s u a w q) :
    ∃ p, Quadratics s u a (trim w) p := by
  choose g h d using e
  refine ⟨insertRows s u a g q,⟨?_,⟨?_,?_,?_,?_,?_⟩⟩⟩
  · intro i hi
    rcases hi with hi|hi
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · have eq : trim w 156 = 0 := rfl
        simpa only [corrected,eq,Pi.zero_apply,show insertRows s u a g q 156 =
          C (firstFactor s u a)*X 5^2 by rfl] using row156 c
      · rw [keep w (i:=51) (by unfold known; decide),show insertRows s u a g q 51 = q 51 by rfl]
        exact r.check 51 (by decide)
      · rw [keep w (i:=55) (by unfold known; decide),show insertRows s u a g q 55 = q 55 by rfl]
        exact r.check 55 (by decide)
      · rw [keep w (i:=178) (by unfold known; decide),show insertRows s u a g q 178 = q 178 by rfl]
        exact r.check 178 (by decide)
    · obtain ⟨i,rfl⟩ := hi
      rw [inserted]
      have eq : trim w (five i) = 0 := by fin_cases i <;> rfl
      simpa only [corrected,eq,Pi.zero_apply] using h i
  · rfl
  · intro i
    rw [inserted]
    exact d i
  · rw [show insertRows s u a g q 51 = q 51 by rfl]
    exact r.at51
  · rw [show insertRows s u a g q 55 = q 55 by rfl]
    exact r.at55
  · rw [show insertRows s u a g q 178 = q 178 by rfl]
    exact r.at178


end
end Ericksen.AppendixJ.Quadratic
