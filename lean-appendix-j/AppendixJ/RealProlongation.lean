import AppendixJ.DifferentiatedSeeds

namespace Ericksen.AppendixJ
open MvPolynomial
set_option maxHeartbeats 1400000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "R" => MvPolynomial (Fin 17) ℝ
local notation "extend" => MvPolynomial.map (σ := Fin 17) Complex.ofRealHom
variable (F : Fin 3 → Fin 17 → R) (S : Set R)

noncomputable def complexColumns : Matrix (Fin 17) (Fin 3) P :=
  fun j i => extend (F i j)

/-- Extend actual coefficients to the complex field, preserving the
order of the outer and inner derivatives. -/
theorem complexColumns_action (i : Fin 3) (p : R) :
    stateDeriv (complexColumns F) (some i) (extend p) =
      extend (mkDerivation ℝ (F i) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [stateDeriv,derivation_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hp,
      stateDeriv_X,mkDerivation_X]
    rfl

noncomputable def realWord : List (Fin 3) → R → R
  | [], p => p
  | i :: w, p => mkDerivation ℝ (F i) (realWord w p)

theorem complexColumns_word (w : List (Fin 3)) (p : R) :
    spatialWord (complexColumns F) w (extend p) = extend (realWord F w p) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [spatialWord,realWord,ih,complexColumns_action]

/-- This presentation starts with real equations and takes the radical
after extending the entire family of differentiated rows. -/
noncomputable def realWordIdeal : Ideal P :=
  (Ideal.span {q | ∃ p ∈ S, ∃ w, q = extend (realWord F w p)}).radical

theorem realWordIdeal_eq :
    realWordIdeal F S = (prolongation (complexColumns F) (extend '' S)).radical := by
  unfold realWordIdeal prolongation
  congr 2
  ext q
  constructor
  · rintro ⟨p,hp,w,rfl⟩
    exact ⟨extend p,⟨p,hp,rfl⟩,w,(complexColumns_word F w p).symm⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,w,rfl⟩
    exact ⟨p,hp,w,complexColumns_word F w p⟩

theorem complex_weight {p : R} {n : ℕ} (h : IsWeightedHomogeneous cylinderWeight p n) :
    IsWeightedHomogeneous cylinderWeight (extend p) n := by
  intro d hd
  apply h
  intro z
  exact hd (by rw [coeff_map,z,map_zero])

theorem realWordIdeal_stable
    (wt : ∀ i j, IsWeightedHomogeneous cylinderWeight (F i j) (cylinderWeight j + 1))
    (hom : ∀ p ∈ S, ∃ n, IsWeightedHomogeneous cylinderWeight p n) :
    PreservesEquations (stateDeriv (complexColumns F)) (realWordIdeal F S) := by
  rw [realWordIdeal_eq]
  apply PreservesEquations.radical
  apply prolongation_stable _ _ (fun j i => complex_weight (wt i j))
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨n,hn⟩ := hom p hp
  exact ⟨n,complex_weight hn⟩

variable (b : Fin 3 → Fin 3 → Fin 3 → R)

/-- The defect has the same sign as the commutator of derivations. -/
noncomputable def realDefect (i j : Fin 3) (n : Fin 17) : R :=
  mkDerivation ℝ (F i) (F j n) - mkDerivation ℝ (F j) (F i n) - ∑ k, b i j k * F k n

theorem realWordIdeal_brackets (read : ∀ i j k, extend (b i j k) = bracketRow X i j k)
    (seed : ∀ i j n, realDefect F b i j n ∈ S) :
    BracketEquations (realWordIdeal F S) (complexColumns F) := by
  intro i j n
  have e : extend (realDefect F b i j n) ∈ realWordIdeal F S :=
    Ideal.le_radical (Ideal.subset_span ⟨_,seed i j n,[],rfl⟩)
  simp only [realDefect,map_sub,map_sum,map_mul,read,← complexColumns_action] at e
  exact e

theorem realWordIdeal_data
    (wt : ∀ i j, IsWeightedHomogeneous cylinderWeight (F i j) (cylinderWeight j + 1))
    (hom : ∀ p ∈ S, ∃ n, IsWeightedHomogeneous cylinderWeight p n)
    (read : ∀ i j k, extend (b i j k) = bracketRow X i j k)
    (seed : ∀ i j n, realDefect F b i j n ∈ S)
    (cover : BracketCover (realWordIdeal F S)) :
    InvariantData (realWordIdeal F S) (complexColumns F) :=
  ⟨(realWordIdeal_stable F S wt hom).radical,
    (realWordIdeal_brackets F S b read seed).restrict Ideal.le_radical,
    fun j i => complex_weight (wt i j),cover⟩

end Ericksen.AppendixJ
