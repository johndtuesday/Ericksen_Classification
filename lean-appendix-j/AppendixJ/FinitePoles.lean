import AppendixJ.ProjectiveCurve
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.KrullDimension.Basic

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}

/-- Each prime above a nonzero element in a Noetherian curve domain
is already minimal over that element. -/
theorem finite_primes_on_curve {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (dim : ringKrullDim R ≤ 1) (a : R) (nz : a ≠ 0) :
    {p : Ideal R | p.IsPrime ∧ a ∈ p}.Finite := by
  have kd : Ring.KrullDimLE 1 R :=
    (Order.krullDimLE_iff 1 (PrimeSpectrum R)).mpr (by rw [Nat.cast_one]; exact dim)
  let I := Ideal.span ({a} : Set R)
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset
  rintro p ⟨hp,h⟩
  haveI := hp
  obtain ⟨q,hq,le⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem p).2 h)
  have nq : q ≠ ⊥ := by
    intro z
    have m : a ∈ q := hq.1.2 (Ideal.subset_span rfl)
    exact nz (z ▸ m : a ∈ (⊥ : Ideal R))
  have mx := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp kd q nq hq.1.1
  exact (mx.eq_of_le hp.ne_top le) ▸ hq

variable (G : GenericSlice K Z)
noncomputable def GenericSlice.chartKernel (q : Fin 17) (y : ProjectiveReading Z) (e : y.q = q) :
    Ideal (P ⧸ RingHom.ker (G.localMap q)) :=
  RingHom.ker (Ideal.Quotient.lift _ (eval y.x) (fun _ h => G.specialization y.slice (e.symm ▸ h)))

theorem GenericSlice.chartKernel_mem (q : Fin 17) (y : ProjectiveReading Z) (e : y.q = q)
    (p : P) : Ideal.Quotient.mk _ p ∈ G.chartKernel q y e ↔ eval y.x p = 0 := by
  rfl

theorem GenericSlice.chartKernel_inj (q : Fin 17) (y z : ProjectiveReading Z)
    (h : y.q = q) (k : z.q = q) (eq : G.chartKernel q y h = G.chartKernel q z k) : y = z := by
  have same : z.x = y.x := by
    funext j
    have t := (G.chartKernel_mem q z k (centeredReading y.x j)).mp
      (eq ▸ (G.chartKernel_mem q y h _).mpr (by simp [centeredReading]))
    simpa [centeredReading,sub_eq_zero] using t
  exact (y.unique_scale z 1 (by rw [scale_one,same])).2

theorem GenericSlice.finite_zero_fiber (q : Fin 17)
    (dim : ringKrullDim (P ⧸ RingHom.ker (G.localMap q)) ≤ 1)
    (p : P) (nz : G.localMap q p ≠ 0) :
    {y : ProjectiveReading Z | y.q = q ∧ eval y.x p = 0}.Finite := by
  let J := RingHom.ker (G.localMap q)
  haveI : J.IsPrime := RingHom.ker_isPrime _
  let a := Ideal.Quotient.mk J p
  have ne : a ≠ 0 := fun h => nz (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have fin := finite_primes_on_curve dim a ne
  letI := Set.finite_coe_iff.mpr fin
  rw [← Set.finite_coe_iff]
  let f : {y : ProjectiveReading Z | y.q = q ∧ eval y.x p = 0} →
      {I : Ideal (P ⧸ J) | I.IsPrime ∧ a ∈ I} := fun y =>
    ⟨G.chartKernel q y.val y.property.1,RingHom.ker_isPrime _,
      (G.chartKernel_mem q _ _ p).mpr y.property.2⟩
  exact Finite.of_injective f (fun y z e => Subtype.ext
    (G.chartKernel_inj q y.val z.val y.property.1 z.property.1 (congrArg Subtype.val e)))

/-- Only the inhabited charts enter this condition. -/
def GenericSlice.CurveCharts : Prop :=
  ∀ y : ProjectiveReading Z, ringKrullDim (P ⧸ RingHom.ker (G.localMap y.q)) ≤ 1

theorem GenericSlice.finite_poles_on_chart (gen : PolynomialFractions G.φ)
    (dim : G.CurveCharts) (a : K) (q : Fin 17) :
    {y : ProjectiveReading Z | y.q = q ∧ a ∉ G.ring y.q y.x}.Finite := by
  by_cases ne : ∃ y : ProjectiveReading Z, y.q = q
  · obtain ⟨y,rfl⟩ := ne
    obtain ⟨n,d,nd,e⟩ := G.chart_fractions y.slice gen a
    apply (G.finite_zero_fiber _ (dim y) d nd).subset
    rintro z ⟨h,k⟩
    refine ⟨h,Classical.byContradiction fun u => k ?_⟩
    have eq : a * G.localMap z.q d = G.localMap z.q n := by rw [h]; exact e
    exact ⟨eval z.x n / eval z.x d,n,d,u,eq,div_mul_cancel₀ _ u⟩
  · exact Set.finite_empty.subset fun y h => (ne ⟨y,h.1⟩).elim

theorem GenericSlice.finite_poles (gen : PolynomialFractions G.φ)
    (dim : G.CurveCharts) (a : K) :
    {y : ProjectiveReading Z | a ∉ G.ring y.q y.x}.Finite :=
  (Set.finite_iUnion (G.finite_poles_on_chart gen dim a)).subset
    (fun y h => Set.mem_iUnion.mpr ⟨y.q,rfl,h⟩)

end Ericksen.AppendixJ
