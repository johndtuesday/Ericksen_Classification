import AppendixJ.ConstantClassification
import AppendixJ.ConstantPressure
import AppendixJ.StationaryCurvature
import AppendixJ.GeneratorLifts

open Ericksen.AppendixJ

/-- The benchmark center (2, β, 1) with β² = -5, normalized in slot 6.
Both choices of β and either sign of the last coordinate are permitted. -/
example (β w : ℂ) (β2 : β^2 = -5) (w2 : w^2 = 1/4) :
    ConstantJet (1/4) 4 (heisenbergState (β/2) w) := by
  have null : jointNullCenter (1/4) 4 ![1,β/2,w] := by
    constructor <;> simp [div_pow,β2,w2] <;> norm_num
  simpa using scaled_center_jet (by norm_num) (by norm_num) null 1

/-- A nonzero derivative slot disqualifies a constant state even when
the bracket entries are left unchanged. -/
example (v w t : ℂ) (nz : t ≠ 0) :
    ¬ ConstantJet (1/4) 4 (Function.update (heisenbergState v w) 16 t) := by
  intro h
  exact nz (by simpa using h.tail 16 (by decide))

/-- A nonzero real bracket is impossible at the same spectrum. -/
example (x : Fin 17 → ℝ) (one : x 6 = 1) :
    ¬ ConstantJet (1/4) 4 (fun i => (x i : ℂ)) := by
  intro h
  have eq := no_real_constant_jet (s := 1/4) (u := 4) (by constructor <;> norm_num) x h
  exact one_ne_zero (one.symm.trans (congrFun eq 6))

/-- The third axis leaves exactly q₀ free, even at the benchmark ratio. -/
example (q : Fin 6 → ℂ) :
    generatorRows 0 0 1 (-1/4) q = 0 ↔ ∀ i, i ≠ 0 → q i = 0 :=
  axis_kernel (by norm_num) (by norm_num) (Or.inr (Or.inr ⟨rfl,rfl,one_ne_zero,rfl⟩)) q
