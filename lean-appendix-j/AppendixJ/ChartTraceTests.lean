import AppendixJ.VolumeSamples
import AppendixJ.OrderedWedges

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)
variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)

variable (Δ : Fin m → Derivation ℂ K K)

/-- A finite family of identities in a function field. The tests range
over bounded monomials and increasing choices of coordinate rows. -/
def TraceTests (p : J) : Prop :=
  ∀ b ∈ π.samples p, ∀ s : I → Fin 17, StrictMono s →
    logarithmicPush π.E C (b * wedgeValue (coordinateRows (G.normalizedMap π.f p) Δ) s)
      ∈ ordinaryVolumes π.t p

/-- The actual family of volumes tested on this chart. -/
def testVolumes (p : J) : Set K :=
  {v | ∃ b ∈ π.samples p, ∃ s : I → Fin 17, StrictMono s ∧
    v = b * wedgeValue (coordinateRows (G.normalizedMap π.f p) Δ) s}

theorem testVolumes_finite (p : J) : (testVolumes π Δ p).Finite := by
  let f : K × (I → Fin 17) → K :=
    fun x => x.1 * wedgeValue (coordinateRows (G.normalizedMap π.f p) Δ) x.2
  apply (((π.samples p).finite_toSet.prod (Set.finite_univ (α := I → Fin 17))).image f).subset
  rintro _ ⟨b,hb,s,_,rfl⟩
  exact ⟨(b,s),⟨hb,Set.mem_univ _⟩,rfl⟩

theorem traceTests_iff_finite (p : J) :
    TraceTests π C Δ p ↔
      ∀ v ∈ testVolumes π Δ p, logarithmicPush π.E C v ∈ ordinaryVolumes π.t p := by
  constructor
  · rintro h _ ⟨b,hb,s,hs,rfl⟩
    exact h b hb s hs
  · exact fun h b hb s hs => h _ ⟨b,hb,s,hs,rfl⟩

theorem testVolumes_subset (p : J) :
    testVolumes π Δ p ⊆ wedgeModule (G.normalizedMap π.f p).range.toSubring
      (coordinateRows (G.normalizedMap π.f p) Δ) := by
  rintro _ ⟨b,hb,s,_,rfl⟩
  let a : (G.normalizedMap π.f p).range.toSubring := ⟨b,π.samples_mem p hb⟩
  exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self s))

theorem TraceTests.wedges {p : J} (test : TraceTests π C Δ p) {u : K}
    (hu : u ∈ wedgeModule (G.normalizedMap π.f p).range.toSubring
      (coordinateRows (G.normalizedMap π.f p) Δ)) :
    logarithmicPush π.E C u ∈ ordinaryVolumes π.t p := by
  let ψ := G.normalizedMap π.f p
  have all (b : ψ.range.toSubring) :
      logarithmicPush π.E C ((b : K) * u) ∈ ordinaryVolumes π.t p := by
    rw [ordered_wedge_span] at hu
    induction hu using Submodule.span_induction generalizing b with
    | mem x hx =>
      obtain ⟨s,hs,rfl⟩ := hx
      exact π.push_samples C p _ (fun c hc => test c hc s hs) b.property
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add,map_add]
      exact Submodule.add_mem _ (hx b) (hy b)
    | smul a x _ hx =>
      change logarithmicPush π.E C ((b : K) * ((a : K) * x)) ∈ _
      rw [← mul_assoc]
      exact hx (b*a)
  simpa using all 1

/-- The finite test is equivalent to the trace condition on the full
module of polynomial coordinate wedges of a single affine chart. -/
theorem traceTests_iff_wedges (p : J) :
    TraceTests π C Δ p ↔ ∀ u ∈ wedgeModule (G.normalizedMap π.f p).range.toSubring
      (coordinateRows (G.normalizedMap π.f p) Δ),
      logarithmicPush π.E C u ∈ ordinaryVolumes π.t p := by
  constructor
  · exact fun h _ hu => TraceTests.wedges π C Δ h hu
  · intro h
    exact (traceTests_iff_finite π C Δ p).mpr fun v hv => h v (testVolumes_subset π Δ p hv)

end Ericksen.AppendixJ
