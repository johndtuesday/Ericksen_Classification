import AppendixJ.IntegralRows

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
local notation "I" => Fin m
local notation "W" => (Fin m → K)
local notation "Sq" => Matrix (Fin m) (Fin m) K
variable (Δ : Fin m → Derivation ℂ K K) (Y : Matrix (Fin m) (Fin m) K)
variable {E : Type} [Field E] [Algebra E K] [FiniteDimensional E K] [Algebra.IsSeparable E K]

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E] [IsFractionRing R E]
  [Algebra R K] [IsScalarTower R E K]

noncomputable def relativeWedge (x : I → K) : K :=
  (Matrix.of fun i => differentialRow Δ (x i)).det / Y.det

include E
/-- The base prime kills the specialization of an integral multiple of
every coordinate wedge at every branch of the integral closure. -/
theorem integral_volume_branch (unit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (base : ∀ r : R, differentialRow Δ (algebraMap R K r) ∈ Submodule.span R (Set.range Y))
    (vol : Y.det ≠ 0) {x : I → K} (hx : ∀ i, IsIntegral R (x i)) {b : K} (hb : IsIntegral R b)
    {f : R} (nf : f ≠ 0) (P : Ideal (integralClosure R K)) [P.IsMaximal]
    (hf : algebraMap R (integralClosure R K) f ∈ P) :
    VanishesAbove P (algebraMap R K f * (b * relativeWedge Δ Y x)) := by
  let B := integralClosure R K
  letI : IsDedekindDomain B := integralClosure.isDedekindDomain R E K
  letI : Module.Finite R B := IsIntegralClosure.finite R E K B
  have rows := rowOnRing_base (B := B) Δ Y base
  exact branch_vanish P Y (nat_residue P unit) (rowOnRing Δ B) (rowOnRing_mul Δ)
    rows hf (closure_base_nonzero E K nf) (rows f) (fun i => ⟨x i,hx i⟩) ⟨b,hb⟩ vol

/-- The scalar numerator descends to the base prime. -/
theorem integral_volume_contract (unit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (base : ∀ r : R, differentialRow Δ (algebraMap R K r) ∈ Submodule.span R (Set.range Y))
    (vol : Y.det ≠ 0) {x : I → K} (hx : ∀ i, IsIntegral R (x i)) {b : K} (hb : IsIntegral R b)
    (J : Ideal R) [J.IsPrime] {f : R} (nf : f ≠ 0) (hf : f ∈ J)
    {a c : R} (eq : algebraMap R E a * (algebraMap R E f *
      Algebra.trace E K (b * relativeWedge Δ Y x)) = algebraMap R E c) : c ∈ J := by
  letI : IsDedekindDomain (integralClosure R K) := integralClosure.isDedekindDomain R E K
  refine trace_contract (E := E) J nf hf (algebraMap R K f * (b * relativeWedge Δ Y x))
    (fun P _ h => integral_volume_branch (E := E) Δ Y unit base vol hx hb nf P h)
    (a := a) ?_
  rw [IsScalarTower.algebraMap_apply R E K f,← Algebra.smul_def (algebraMap R E f),map_smul,smul_eq_mul]
  exact eq

end Ericksen.AppendixJ
