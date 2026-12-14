import AppendixJ.PrimeCancellation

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

variable {T : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]
  [Algebra T E] [IsFractionRing T E] [Algebra T K] [IsScalarTower T E K]

/-- Trace regularity of top forms over a factorial base in equal
characteristic zero. No restriction on the ramification index,
number of branches, or a common primitive generator is needed. -/
theorem wedge_regularity (unit : ∀ n : ℕ, 0 < n → IsUnit (n : T))
    (base : ∀ r : T, differentialRow Δ (algebraMap T K r) ∈ Submodule.span T (Set.range Y))
    (vol : Y.det ≠ 0) {x : I → K} (hx : ∀ i, IsIntegral T (x i)) {b : K} (hb : IsIntegral T b) :
    ∃ y : T, algebraMap T E y = Algebra.trace E K (b * relativeWedge Δ Y x) := by
  apply cancel_denominators
  intro f hf a c eq
  let P : Ideal T := Ideal.span {f}
  letI : P.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let R := Localization.subalgebra E P.primeCompl P.primeCompl_le_nonZeroDivisors
  letI : IsLocalization.AtPrime R P := by unfold R; infer_instance
  letI : IsFractionRing R E := IsFractionRing.isFractionRing_of_isLocalization
    P.primeCompl R E P.primeCompl_le_nonZeroDivisors
  letI : IsPrincipalIdealRing R := prime_chart_pid R hf (P := P) rfl
  letI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  letI : Algebra R K := Algebra.compHom K (algebraMap R E)
  letI : IsScalarTower R E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower T R K := IsScalarTower.of_algebraMap_eq fun t =>
    IsScalarTower.algebraMap_apply T E K t
  let j := algebraMap T R
  have nu (n : ℕ) (hn : 0 < n) : IsUnit (n : R) := by simpa using (unit n hn).map j
  have nf : j f ≠ 0 := by
    intro e
    exact hf.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective T E)).mp
      (show algebraMap T E f = 0 from congrArg Subtype.val e))
  have mem (t : T) : j t ∈ IsLocalRing.maximalIdeal R ↔ f ∣ t :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R P t).trans Ideal.mem_span_singleton
  exact (mem c).mp (integral_volume_contract (E := E) Δ Y nu
    (localized_rows Δ Y P.primeCompl base) vol (fun i => (hx i).tower_top) hb.tower_top
    (IsLocalRing.maximalIdeal R) nf ((mem f).mpr dvd_rfl) (a := j a) eq)

end Ericksen.AppendixJ
