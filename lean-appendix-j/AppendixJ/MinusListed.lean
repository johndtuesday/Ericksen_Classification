import AppendixJ.MinusMembership

namespace Ericksen.AppendixJ.Minus
open Sparse MvPolynomial
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 210000
local notation "Q" => MvPolynomial (Fin 7) ℂ

/-- The factors left after clearing the powers. -/
structure Units (a r : ℂ) : Prop where
  angle : a ≠ 0
  scale : r ≠ 0
  first : a^2 + 1 ≠ 0
  second : a^2 + r ≠ 0

structure Away (a r : ℂ) : Prop extends Units a r where
  simple : a^4 + r ≠ 0
  distinct : r - 1 ≠ 0

theorem listed3 : q3 ∈ table := List.getElem_mem (l := table) (by decide : 0 < table.length)

theorem listed5 : q5 ∈ table := List.getElem_mem (l := table) (by decide : 1 < table.length)

theorem listed26 : q26 ∈ table := List.getElem_mem (l := table) (by decide : 2 < table.length)

theorem listed32 : q32 ∈ table := List.getElem_mem (l := table) (by decide : 3 < table.length)

theorem listed37 : q37 ∈ table := List.getElem_mem (l := table) (by decide : 4 < table.length)

theorem listed41 : q41 ∈ table := List.getElem_mem (l := table) (by decide : 5 < table.length)

theorem listed43 : q43 ∈ table := List.getElem_mem (l := table) (by decide : 6 < table.length)

theorem listed47 : q47 ∈ table := List.getElem_mem (l := table) (by decide : 7 < table.length)

theorem listed49 : q49 ∈ table := List.getElem_mem (l := table) (by decide : 8 < table.length)

theorem listed56 : q56 ∈ table := List.getElem_mem (l := table) (by decide : 9 < table.length)

theorem listed79 : q79 ∈ table := List.getElem_mem (l := table) (by decide : 10 < table.length)

theorem listed105 : q105 ∈ table := List.getElem_mem (l := table) (by decide : 11 < table.length)

theorem listed156 : q156 ∈ table := List.getElem_mem (l := table) (by decide : 12 < table.length)

theorem listed171 : q171 ∈ table := List.getElem_mem (l := table) (by decide : 13 < table.length)

theorem listed178 : q178 ∈ table := List.getElem_mem (l := table) (by decide : 14 < table.length)

theorem listed179 : q179 ∈ table := List.getElem_mem (l := table) (by decide : 15 < table.length)

theorem listed181 : q181 ∈ table := List.getElem_mem (l := table) (by decide : 16 < table.length)

theorem listed182 : q182 ∈ table := List.getElem_mem (l := table) (by decide : 17 < table.length)

theorem listed187 : q187 ∈ table := List.getElem_mem (l := table) (by decide : 18 < table.length)

theorem listed188 : q188 ∈ table := List.getElem_mem (l := table) (by decide : 19 < table.length)

theorem listed198 : q198 ∈ table := List.getElem_mem (l := table) (by decide : 20 < table.length)

theorem listed213 : q213 ∈ table := List.getElem_mem (l := table) (by decide : 21 < table.length)

end Ericksen.AppendixJ.Minus
