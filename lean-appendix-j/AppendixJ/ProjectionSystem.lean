import AppendixJ.BracketTrace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

/-- A list of linear bracket sections having no common zero away
from the vertex of the given cone. Redundant sections are allowed. -/
structure BracketSystem (Z : Ideal P) (f : Fin n → P) : Prop where
  linear : ∀ i, IsWeightedHomogeneous cylinderWeight (f i) 1
  scales : ∀ i, BracketSection (f i)
  detects : ∀ x ∈ zeroLocus Z, (∀ i, eval x (f i) = 0) → x = 0

theorem BracketSystem.reindex {f : Fin n → P} (sys : BracketSystem Z f)
    (e : Equiv.Perm (Fin n)) : BracketSystem Z (fun i => f (e i)) :=
  ⟨fun i => sys.linear _,fun i => sys.scales _,fun x hx h =>
    sys.detects x hx (fun i => by simpa using h (e.symm i))⟩

theorem bracket_weight_iff (i : Fin 17) : cylinderWeight i = 1 ↔ i.val < 9 := by
  fin_cases i <;> decide

/-- Start with the nine bracket coordinates, padding the list only
to avoid a dimension assumption before proving the bound. -/
noncomputable def firstBrackets (n : ℕ) (i : Fin n) : P :=
  if h : i.val < 9 then X (⟨i.val, by omega⟩ : Fin 17) else 0

theorem firstBrackets_system (cover : CoversPuncture Z) (hn : 9 ≤ n) :
    BracketSystem Z (firstBrackets n) := by
  constructor
  · intro i
    unfold firstBrackets
    split
    next h =>
      have wt : cylinderWeight (⟨i.val,by omega⟩ : Fin 17) = 1 := (bracket_weight_iff _).2 h
      simpa only [wt] using isWeightedHomogeneous_X ℂ cylinderWeight (⟨i.val,by omega⟩ : Fin 17)
    next => exact isWeightedHomogeneous_zero ..
  · intro i L _ _ φ a
    unfold firstBrackets
    split
    next h =>
      rw [orbit_variable,(bracket_weight_iff _).2 h,pow_one]
    next => simp
  · intro x hx zero
    by_contra nz
    obtain ⟨y,u,hy⟩ := cover x hx nz
    have lt := (bracket_weight_iff _).mp y.slice.weight
    have h := zero ⟨y.q.val,by omega⟩
    exact (reading_before_scale hy).1 (by simpa [firstBrackets,lt] using h)

theorem bracket_difference {a b : P} (ha : BracketSection a) (hb : BracketSection b)
    (c : ℂ) : BracketSection (a - C c * b) := by
  intro L _ _ φ u
  have e : orbitEval φ u (C c) = φ (C c) :=
    ((orbitEval φ u).commutes c).trans (φ.commutes c).symm
  rw [map_sub,map_mul,ha,hb,e,map_sub,map_mul]
  ring

theorem weight_difference {a b : P} (ha : IsWeightedHomogeneous cylinderWeight a 1)
    (hb : IsWeightedHomogeneous cylinderWeight b 1) (c : ℂ) :
    IsWeightedHomogeneous cylinderWeight (a - C c * b) 1 := by
  have h : IsWeightedHomogeneous cylinderWeight (C c * b) 1 := by
    simpa using (isWeightedHomogeneous_C cylinderWeight c).mul hb
  exact (weightedHomogeneousSubmodule ℂ cylinderWeight 1).sub_mem ha h

/-- The defining orbit criterion already supplies stability under
nonzero rescaling, without a further invariance hypothesis. -/
theorem GenericSlice.closed_scale (G : GenericSlice K Z)
    (x : Fin 17 → ℂ) (hx : x ∈ zeroLocus Z) (u : ℂˣ) :
    scale cylinderWeight u x ∈ zeroLocus Z := by
  let ψ : P →ₐ[ℂ] P := aeval (fun i => C (u : ℂ) ^ cylinderWeight i * X i)
  have eq (t : K) : (orbitEval G.φ t).comp ψ =
      orbitEval G.φ (algebraMap ℂ K (u : ℂ) * t) := by
    ext i
    simp [ψ,orbit_variable,mul_pow,mul_assoc,orbitEval]
  have atx : (eval x).comp ψ.toRingHom = eval (scale cylinderWeight u x) := by
    ext i <;> simp [ψ,scale]
  intro p hp
  have mem : ψ p ∈ Z := by
    refine (G.dense _).mpr (fun t nt => ?_)
    rw [← AlgHom.comp_apply,eq]
    exact (G.dense _).mp hp _ (mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr u.ne_zero) nt)
  rw [← atx]
  exact hx _ mem

end Ericksen.AppendixJ
