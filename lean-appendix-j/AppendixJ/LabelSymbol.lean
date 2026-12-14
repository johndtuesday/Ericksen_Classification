import AppendixJ.LabelFrame

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 10000
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def symbolCurl (r : ℂ) (E : Fin 3 → Fin 6 → M) (i j : Fin 3) (k : Fin 9) :=
  labelSymbol r (labelIndex i k) (E j) - labelSymbol r (labelIndex j k) (E i)

/-- Modulo the algebra of readings, only the symbol contributes.
The two selected second readings eliminate its full kernel. -/
theorem symbol_unique {r : ℂ} (hr : r ≠ 0) (hs : r + 1 ≠ 0) (E : Fin 3 → Fin 6 → M)
    (curl : ∀ i j k, symbolCurl r E i j k = 0)
    (u : E 2 0 = 0) (v : E 2 4 = 0) (i : Fin 3) (j : Fin 6) : E i j = 0 := by
  fin_cases i <;> fin_cases j
  · trans (-1 : ℂ) • symbolCurl r E 0 1 1
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 0 2 0 + (1 : ℂ) • E 2 0 + (-r/2 : ℂ) • E 2 4
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-(r + 1)/(2*r) : ℂ) • symbolCurl r E 0 1 2 + (-1/2 : ℂ) • symbolCurl r E 0 1 4
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs] <;> ring
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 0 2 5
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (2/r : ℂ) • symbolCurl r E 0 1 5
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 0 2 8 + (-r/2 : ℂ) • E 2 4
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (1 : ℂ) • symbolCurl r E 0 1 0 + (-1 : ℂ) • symbolCurl r E 0 1 8
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (1/(2*(r + 1)) : ℂ) • symbolCurl r E 0 1 4
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 0 1 7 + (-1 : ℂ) • symbolCurl r E 0 2 0 + (1 : ℂ) • symbolCurl r E 0 2 8 + (1 : ℂ) • E 2 0
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (1 : ℂ) • symbolCurl r E 0 1 3 + (1 : ℂ) • symbolCurl r E 0 1 7 + (-1 : ℂ) • symbolCurl r E 0 2 8 + (-r/2 : ℂ) • E 2 4
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-2/r : ℂ) • symbolCurl r E 0 1 8
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 1 2 8
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · exact u
  · trans (-1/(2*r) : ℂ) • symbolCurl r E 0 2 2
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (-1 : ℂ) • symbolCurl r E 0 2 7
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars; field_simp [hr,hs]
    · simp [curl,u,v]
  · trans (1 : ℂ) • symbolCurl r E 0 2 3 + (1 : ℂ) • symbolCurl r E 0 2 7
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]
  · exact v
  · trans (-1/(2*r) : ℂ) • symbolCurl r E 0 2 2 + (1 : ℂ) • symbolCurl r E 1 2 7
    · dsimp [symbolCurl,labelSymbol,labelIndex,finProdFinEquiv]
      match_scalars <;> field_simp [hr,hs]
    · simp [curl,u,v]

end
end Ericksen.AppendixJ
