import Ericksen.FrameCoefficients

namespace Ericksen.Frame
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def firstRows (d : Vec 3) (v : Fin 27 → M) (j : Fin 21) := row (aRow d j) v
def firstSolve (d : Vec 3) (r : Fin 21 → M) (q : Fin 6 → M) (k : Fin 27) :=
  row (aRight d k) r + row (nRow (ratio d) k) q

/-- T in pair-major order. Each block is N_i E_j − N_j E_i. -/
def secondRows (ρ : ℝ) (E : Fin 18 → M) (s : Fin 27) : M :=
  let p := (unpack (m := 3) (n := 9) s).1
  let k := (unpack (m := 3) (n := 9) s).2
  row (nRow ρ (idx (lo p) k)) (fun l => E (idx (hi p) l)) -
    row (nRow ρ (idx (hi p) k)) (fun l => E (idx (lo p) l))

def secondSolve (ρ : ℝ) (R : Fin 27 → M) (τ : Fin 2 → M) (k : Fin 18) :=
  row (tRight ρ k) R + row (zRow ρ k) τ

/-- H has three copies of T followed by the 18 ordered commutator rows. -/
def thirdRows (ρ : ℝ) (W : Fin 54 → M) : Fin 99 → M :=
  Fin.append
    (fun a : Fin 81 =>
      let ij := unpack (m := 3) (n := 27) a
      secondRows ρ (fun j => W (idx ij.1 j)) ij.2)
    (fun a : Fin 18 =>
      let pl := unpack (m := 3) (n := 6) a
      W (idx (lo pl.1) (idx (hi pl.1) pl.2 : Fin 18)) -
        W (idx (hi pl.1) (idx (lo pl.1) pl.2 : Fin 18)))

def thirdSolve (ρ : ℝ) (K : Fin 99 → M) (j : Fin 54) := row (hRight ρ j) K

end
end Ericksen.Frame
