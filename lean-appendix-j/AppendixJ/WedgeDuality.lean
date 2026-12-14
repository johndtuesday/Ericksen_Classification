import AppendixJ.PivotSpan

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open Matrix MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m : ℕ}
local notation "I" => Fin m
local notation "J" => Fin (m+1)
variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)
  (Δ : Fin m → Derivation ℂ K K) (log : LogarithmicCoordinates C π.t Δ)
  (nz : C.logVolume ≠ 0)

theorem wedgeCoefficient_relative (p : J) (s : I → Fin 17) :
    wedgeCoefficient π C Δ p s = relativeWedge Δ (pivotBasis C π.t p)
      (fun i => G.normalizedMap π.f p (X (s i))) := by
  rw [relativeWedge,pivotBasis_det C π.t π.independent.ne_zero,div_eq_mul_inv,mul_inv,
    wedgeCoefficient,affineCoefficient,map_inv₀]
  unfold wedgeValue coordinateRows
  ring

include nz in
theorem pivotBasis_nonzero (p : J) : (pivotBasis C π.t p).det ≠ 0 := by
  rw [pivotBasis_det C π.t π.independent.ne_zero]
  exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap π.E K).injective).mpr
    (overlapProduct_ne π.independent.ne_zero p p)) nz

theorem scalar_units (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ) (hn : 0 < n) :
    IsUnit (n : T) := by
  have nz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa using (isUnit_iff_ne_zero.mpr nz).map (algebraMap ℂ T)

include log nz

/-- Trace duality for every normalized coordinate wedge and every
multiplier on the entire source chart, with no local tests as input. -/
theorem wedgeCoefficient_dual (p : J) (s : I → Fin 17) :
    wedgeCoefficient π C Δ p s ∈ π.traceDual p := by
  intro b hb
  let T := chartBase π.t p
  letI := π.finite
  letI : CharZero π.E := charZero_of_injective_algebraMap (algebraMap ℂ π.E).injective
  letI : Algebra T K := Algebra.compHom K (algebraMap T π.E)
  letI : IsScalarTower T π.E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower ℂ T K := IsScalarTower.of_algebraMap_eq fun c =>
    IsScalarTower.algebraMap_apply ℂ π.E K c
  letI : IsFractionRing T π.E := chartBase_fractions π.independent.ne_zero π.generate p
  let e := (chartVars_independent π.independent π.generate p).aevalEquiv
  letI : UniqueFactorizationMonoid T := e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have coeffs (i : J) : ∃ r : T, algebraMap T K r = G.normalizedMap π.f p (π.f i) :=
    ⟨⟨_,chartRatio_mem π.independent.ne_zero p i⟩,π.ratio_image p i⟩
  have lift (a : π.E) (h : a ∈ T) : ∃ c : T, algebraMap T K c = algebraMap π.E K a :=
    ⟨⟨a,h⟩,rfl⟩
  have base (r : T) : differentialRow Δ (algebraMap T K r) ∈
      Submodule.span T (Set.range (pivotBasis C π.t p)) :=
    pivot_base_span C π.t Δ π.independent.ne_zero log p lift r.property
  have ints (i : I) : IsIntegral T (G.normalizedMap π.f p (X (s i))) :=
    integral_normalized_map π p coeffs ⟨_,rfl⟩
  rw [wedgeCoefficient_relative]
  obtain ⟨y,hy⟩ := wedge_regularity (E := π.E) Δ _ (scalar_units T) base
    (pivotBasis_nonzero π C nz p) ints (integral_normalized_map π p coeffs hb)
  exact hy ▸ y.property

theorem all_wedges_dual (p : J) : WedgeDuality π C Δ p :=
  fun s _ => wedgeCoefficient_dual π C Δ log nz p s

theorem all_trace_tests (p : J) : TraceTests π C Δ p :=
  (traceTests_iff_duality π C Δ p).mpr (all_wedges_dual π C Δ log nz p)

theorem pole_plan_passes {p : J} (D : PolePlan π C Δ p) : D.passes :=
  D.iff_duality.mpr (all_wedges_dual π C Δ log nz p)

end Ericksen.AppendixJ
