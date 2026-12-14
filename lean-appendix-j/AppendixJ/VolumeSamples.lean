import AppendixJ.PushRatios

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

/-- Image in K of the polynomial algebra of the target chart. -/
noncomputable def FiniteBracketMap.coefficients (p : J) : Subalgebra ℂ K :=
  Algebra.adjoin ℂ (Set.range fun i => G.normalizedMap π.f p (π.f i))

theorem FiniteBracketMap.chart_bound (p : J) :
    ∃ N : ℕ, ∀ g, G.normalizedMap π.f p g ∈
      Submodule.span (π.coefficients p) (lowMonomials (G.normalizedMap π.f p) N) :=
  BracketSystem.bounded_generators _ π.system
    (fun j => ⟨⟨_,Algebra.subset_adjoin (Set.mem_range_self j)⟩,rfl⟩)
    G.gradedCone (G.normalized_hit p (π.nz p))

noncomputable def FiniteBracketMap.chartBound (p : J) : ℕ := by
  classical
  exact Nat.find (π.chart_bound p)

noncomputable def FiniteBracketMap.samples (p : J) : Finset K :=
  (lowMonomials_finite (G.normalizedMap π.f p) (π.chartBound p)).toFinset

theorem FiniteBracketMap.samples_mem (p : J) {b : K} (hb : b ∈ π.samples p) :
    b ∈ (G.normalizedMap π.f p).range := by
  obtain ⟨d,_,rfl⟩ := (Set.Finite.mem_toFinset _).mp hb
  exact ⟨_,rfl⟩

theorem FiniteBracketMap.samples_span (p : J) {b : K}
    (hb : b ∈ (G.normalizedMap π.f p).range) :
    b ∈ Submodule.span (π.coefficients p) (π.samples p : Set K) := by
  classical
  obtain ⟨g,rfl⟩ := hb
  rw [samples,Set.Finite.coe_toFinset]
  exact Nat.find_spec (π.chart_bound p) g

/-- The condition on the image of a volume is stable over the target
polynomial algebra, even if its coefficients lie outside ℂ. -/
theorem FiniteBracketMap.push_coeff (p : J) {b : K} (hb : b ∈ π.coefficients p)
    (v : K) (hv : logarithmicPush π.E C v ∈ ordinaryVolumes π.t p) :
    logarithmicPush π.E C (b*v) ∈ ordinaryVolumes π.t p := by
  unfold coefficients at hb
  induction hb using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [π.push_ratio]
    exact ordinaryVolumes_ratio π.independent.ne_zero p j hv
  | algebraMap c =>
    rw [← Algebra.smul_def,map_smul]
    exact Submodule.smul_mem _ c hv
  | add x y _ _ hx hy =>
    rw [add_mul,map_add]
    exact Submodule.add_mem _ (hx v hv) (hy v hv)
  | mul x y _ _ hx hy =>
    rw [mul_assoc]
    exact hx _ (hy _ hv)

theorem FiniteBracketMap.push_samples (p : J) (v : K)
    (test : ∀ b ∈ π.samples p, logarithmicPush π.E C (b*v) ∈ ordinaryVolumes π.t p)
    {b : K} (hb : b ∈ (G.normalizedMap π.f p).range) :
    logarithmicPush π.E C (b*v) ∈ ordinaryVolumes π.t p := by
  have mem := π.samples_span p hb
  clear hb
  induction mem using Submodule.span_induction with
  | mem x hx => exact test x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul,map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    change logarithmicPush π.E C ((c : K)*x*v) ∈ _
    rw [mul_assoc]
    exact π.push_coeff C p c.property _ hx

end Ericksen.AppendixJ
