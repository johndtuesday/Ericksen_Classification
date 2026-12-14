import Ericksen.Compatibility

namespace Ericksen.Frame
noncomputable section
open Local Compatibility
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := List (Fin n × ℝ)

/-- A sparse row acts on readings or on polynomials with the same real weights. -/
def row {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a : Row n) (v : Fin n → M) : M :=
  match a with
  | [] => 0
  | (j,w) :: tail => w • v j + row tail v

def idx {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m*n) := finProdFinEquiv (i,j)
def unpack {m n : ℕ} (k : Fin (m*n)) := (finProdFinEquiv (m := m) (n := n)).symm k

@[simp] theorem unpack_idx {m n : ℕ} (i : Fin m) (j : Fin n) : unpack (idx i j) = (i,j) :=
  finProdFinEquiv.symm_apply_apply _
@[simp] theorem idx_unpack {m n : ℕ} (k : Fin (m*n)) :
    idx (unpack k).1 (unpack k).2 = k := finProdFinEquiv.apply_symm_apply _

def lo : Fin 3 → Fin 3 := ![0,0,1]
def hi : Fin 3 → Fin 3 := ![1,2,2]
def qSlot : Fin 6 → Fin 27 := ![10,18,19,23,24,26]
def tSlot : Fin 2 → Fin 18 := ![12,16]

def ratio (d : Vec 3) := (d 0-d 1)/(d 1-d 2)
structure Spectrum (d : Vec 3) : Prop where
  unit0 : d 0 ≠ 0
  unit1 : d 1 ≠ 0
  unit2 : d 2 ≠ 0
  gap01 : d 0-d 1 ≠ 0
  gap02 : d 0-d 2 ≠ 0
  gap12 : d 1-d 2 ≠ 0

theorem ratio_units {d : Vec 3} (s : Spectrum d) : ratio d ≠ 0 ∧ ratio d + 1 ≠ 0 := by
  refine ⟨div_ne_zero s.gap01 s.gap12,?_⟩
  rw [ratio,div_add_one s.gap12]
  apply div_ne_zero _ s.gap12
  convert s.gap02 using 1
  ring

end
end Ericksen.Frame
