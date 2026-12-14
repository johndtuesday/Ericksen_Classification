import AppendixJ.TraceContraction

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (Δ : Fin m → Derivation ℂ K K) (Y : Matrix (Fin m) (Fin m) K)

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  [Algebra R K] [Algebra B K] [IsScalarTower R B K]

omit [Algebra ℂ K] in
theorem row_span_tower {w : W} (h : w ∈ Submodule.span R (Set.range Y)) :
    w ∈ Submodule.span B (Set.range Y) := by
  induction h using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ha
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have eq : r • x = algebraMap R B r • x := by
      funext i
      simp only [Pi.smul_apply,Algebra.smul_def,IsScalarTower.algebraMap_apply R B K]
    rw [eq]; exact Submodule.smul_mem _ _ hx

noncomputable def rowOnRing (B : Type) [CommRing B] [Algebra B K] : B →+ W where
  toFun b := differentialRow Δ (algebraMap B K b)
  map_zero' := by funext i; simp [differentialRow]
  map_add' x y := by funext i; simp [differentialRow]

theorem rowOnRing_mul (x y : B) :
    rowOnRing Δ B (x*y) = x • rowOnRing Δ B y + y • rowOnRing Δ B x := by
  change differentialRow Δ (algebraMap B K (x*y)) = _
  rw [map_mul,differentialRow_mul]
  funext i
  simp only [rowOnRing,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  rw [Algebra.smul_def x,Algebra.smul_def y]

theorem rowOnRing_base (base : ∀ r : R,
    differentialRow Δ (algebraMap R K r) ∈ Submodule.span R (Set.range Y)) (r : R) :
    rowOnRing Δ B (algebraMap R B r) ∈ Submodule.span B (Set.range Y) := by
  change differentialRow Δ (algebraMap B K (algebraMap R B r)) ∈ _
  rw [← IsScalarTower.algebraMap_apply]
  exact row_span_tower Y (base r)

omit [Algebra R K] [Algebra B K] [IsScalarTower R B K] in
theorem nat_residue (P : Ideal B) [hP : P.IsPrime] (unit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (n : ℕ) (hn : 0 < n) : (n : B) ∉ P := by
  have hu := (unit n hn).map (algebraMap R B)
  rw [map_natCast] at hu
  exact fun h => hP.ne_top (P.eq_top_of_isUnit_mem h hu)

end Ericksen.AppendixJ
