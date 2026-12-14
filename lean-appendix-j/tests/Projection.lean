import AppendixJ.BracketTrace
open Ericksen.AppendixJ Matrix

/-- In the chart with pivot 1 the omitted coordinate 0 may vanish.
Even the ordinary volume has no constant Laurent term at infinity. -/
example : (fun i : Fin 2 => homogeneousPower (m := 2) 1 0 i.succ) = ![-2,1] := by
  decide

/-- Allowing the forbidden simple pole would give the constant.
This checks that nonnegative exponents at q matter. -/
example (t : Fin 2 → ℂ) : chartMonomial t 1 (fun _ => -1) = 1 := by
  simp [chartMonomial]

/-- A repeated endpoint really can occur twice. -/
example {S : ScaleAtlas ℂ ℂ 2} {C : ScaleCharts S} (D : ChartWeights C)
    (z : Fin 3 → ℂ) (b : Fin 2 → ℂ → Fin 2 → ℂ) (ok : ∀ i, D.clears (b i)) :
    D.P.average z (rowVolume (faceRows S 0 (fun _ => 2) b)) ∈ C.extensions :=
  D.face_mem z _ _ _ ok

/-- Odd-dimensional orientation in the section-over-frame convention. -/
example {S : ScaleAtlas ℂ ℂ 3} (C : ScaleCharts S) : C.volume = -C.logVolume := by
  rw [C.orientation]
  ring

/-- Exercise omission in the middle of a list, with two independent
families of signed weights on the other vertices. -/
example (P : VertexWeights (Fin 3) ℂ ℂ) (z : Fin 3 → ℂ) (g : ℂ → ℂ → ℂ) :
    P.eval [0,1,2] (fun x => g (x 0) (x 2)) z =
      P.eval [0,2] (fun x => g (x 0) (x 2)) z := by
  have om : OmitsVertex (1 : Fin 3) (fun x => g (x 0) (x 2)) := by
    intro x y e
    change g (x 0) (x 2) = g (y 0) (y 2)
    rw [e 0 (by decide),e 2 (by decide)]
  conv_lhs => rw [VertexWeights.eval]
  conv_rhs => rw [VertexWeights.eval]
  exact Finset.sum_congr rfl fun a _ => congrArg (P.w 0 a * ·) (P.drop 1 [2] om _)

#print axioms SliceFrames.bracket_trace
#print axioms SliceFrames.higher_invariants
