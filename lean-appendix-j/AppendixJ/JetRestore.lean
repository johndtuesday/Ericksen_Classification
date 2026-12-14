import AppendixJ.LabelSymbol
import AppendixJ.LabelRegular

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

def left (i : Fin 3) := ![(0 : Fin 3),0,1] i
def right (i : Fin 3) := ![(1 : Fin 3),2,2] i

def pairAt (a : Fin 27) : Fin 3 × Fin 9 :=
  match a.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (0,3)
  | 4 => (0,4)
  | 5 => (0,5)
  | 6 => (0,6)
  | 7 => (0,7)
  | 8 => (0,8)
  | 9 => (1,0)
  | 10 => (1,1)
  | 11 => (1,2)
  | 12 => (1,3)
  | 13 => (1,4)
  | 14 => (1,5)
  | 15 => (1,6)
  | 16 => (1,7)
  | 17 => (1,8)
  | 18 => (2,0)
  | 19 => (2,1)
  | 20 => (2,2)
  | 21 => (2,3)
  | 22 => (2,4)
  | 23 => (2,5)
  | 24 => (2,6)
  | 25 => (2,7)
  | _ => (2,8)

/-- Pair-major order 01, 02, 12 in the 27 equations TE = R. -/
def curlRows (r : ℂ) (E : Fin 3 → Fin 6 → M) (a : Fin 27) :=
  symbolCurl r E (left (pairAt a).1) (right (pairAt a).1) (pairAt a).2

def endRead (E : Fin 3 → Fin 6 → M) := ![E 2 0,E 2 4]

/-- The solution of the 16 independent equations with the two
measurements prescribed. Here r = (d₀-d₁)/(d₁-d₂) = -h. -/
def restore (r : ℂ) (R : Fin 27 → M) (t : Fin 2 → M) (i : Fin 3) (k : Fin 6) : M :=
  match i.val,k.val with
  | 0,0 => (-1 : ℂ) • R 1
  | 0,1 => (-1 : ℂ) • R 9 + (1 : ℂ) • t 0 + (-r/2 : ℂ) • t 1
  | 0,2 => (-(r + 1)/(2*r) : ℂ) • R 2 + (-1/2 : ℂ) • R 4
  | 0,3 => (-1 : ℂ) • R 14
  | 0,4 => (2/r : ℂ) • R 5
  | 0,5 => (-1 : ℂ) • R 17 + (-r/2 : ℂ) • t 1
  | 1,0 => (1 : ℂ) • R 0 + (-1 : ℂ) • R 8
  | 1,1 => (1/(2*(r + 1)) : ℂ) • R 4
  | 1,2 => (-1 : ℂ) • R 7 + (-1 : ℂ) • R 9 + (1 : ℂ) • R 17 + (1 : ℂ) • t 0
  | 1,3 => (1 : ℂ) • R 3 + (1 : ℂ) • R 7 + (-1 : ℂ) • R 17 + (-r/2 : ℂ) • t 1
  | 1,4 => (-2/r : ℂ) • R 8
  | 1,5 => (-1 : ℂ) • R 26
  | 2,0 => t 0
  | 2,1 => (-1/(2*r) : ℂ) • R 11
  | 2,2 => (-1 : ℂ) • R 16
  | 2,3 => (1 : ℂ) • R 12 + (1 : ℂ) • R 16
  | 2,4 => t 1
  | 2,5 => (-1/(2*r) : ℂ) • R 11 + (1 : ℂ) • R 25
  | _,_ => 0

theorem map_restore (L : M →ₗ[ℂ] N) (r : ℂ) (R : Fin 27 → M) (t : Fin 2 → M) (i k) :
    L (restore r R t i k) = restore r (L ∘ R) (L ∘ t) i k := by
  fin_cases i <;> fin_cases k <;> simp [restore]

theorem map_curl (L : M →ₗ[ℂ] N) (r : ℂ) (E : Fin 3 → Fin 6 → M) (a : Fin 27) :
    L (curlRows r E a) = curlRows r (fun i => L ∘ E i) a := by
  simp only [curlRows,symbolCurl,map_sub,labelSymbol_linear]

theorem restore_curl {r : ℂ} (nr : r ≠ 0) (ng : r+1 ≠ 0)
    (E : Fin 3 → Fin 6 → M) : restore r (curlRows r E) (endRead E) = E := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    dsimp [restore,curlRows,pairAt,left,right,endRead,symbolCurl,labelIndex,labelSymbol,finProdFinEquiv]
  all_goals match_scalars <;> field_simp [nr,ng] <;> ring

def lowerIndex : Fin 11 → Fin 27 := ![6,10,13,15,18,19,20,21,22,23,24]

def lower (r : ℂ) (R : Fin 27 → M) (t : Fin 2 → M) (i : Fin 11) :=
  R (lowerIndex i) - curlRows r (restore r R t) (lowerIndex i)

theorem lower_curl {r : ℂ} (nr : r ≠ 0) (ng : r+1 ≠ 0)
    (E : Fin 3 → Fin 6 → M) (i : Fin 11) :
    lower r (curlRows r E) (endRead E) i = 0 := by
  rw [lower,restore_curl nr ng,sub_self]

end
end Ericksen.AppendixJ.Jet
