import AppendixJ.ChartWeights

set_option maxHeartbeats 1800000
namespace Ericksen.AppendixJ
open Matrix

variable {K X : Type} [Field K] {m : ℕ}
local notation "J" => Fin (m+1)
local notation "I" => Fin m
local notation "V" => (J → X)
local notation "W" => (I → K)
local notation "R" => (I → V → W)

variable {S : ScaleAtlas K X m} {C : ScaleCharts S}

/-- The chart ring and local conditions used to construct a partition.
Every maximal ideal has a reading at which its elements are nonunits.
One denominator for each individual regular germ suffices. -/
structure ChartLocality (C : ScaleCharts S) where
  A : J → Subring K
  regular : ∀ j z, z ∈ C.U j → A j ≤ S.O z
  points : ∀ j (M : Ideal (A j)), M.IsMaximal →
    ∃ y ∈ C.U j, ∀ a ∈ M, (a : K) ≠ 0 → (a : K)⁻¹ ∉ S.O y
  germ : ∀ j y, y ∈ C.U j → FrameRegular S y (S.g y - C.γ j)
  fraction : ∀ j y, y ∈ C.U j → ∀ r, FrameRegular S y r →
    ∃ d : A j, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ S.O y ∧
      ∀ z ∈ C.U j, FrameRegular S z ((d : K) • r)

variable (L : ChartLocality C)

theorem ChartLocality.finite_fraction (j : J) (y : X) (hy : y ∈ C.U j)
    (t : Finset W) (h : ∀ r ∈ t, FrameRegular S y r) :
    ∃ d : L.A j, (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ S.O y ∧
      ∀ r ∈ t, ∀ z ∈ C.U j, FrameRegular S z ((d : K) • r) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,?_,by simp⟩
    change (1 : K)⁻¹ ∈ S.O y
    rw [inv_one]
    exact (S.O y).one_mem
  | @insert r t _ ih =>
    obtain ⟨d,nd,ud,hd⟩ := L.fraction j y hy r (h _ (Finset.mem_insert_self _ _))
    obtain ⟨e,ne,ue,he⟩ := ih (fun a ha => h _ (Finset.mem_insert_of_mem ha))
    refine ⟨d * e,mul_ne_zero nd ne,?_,?_⟩
    · change ((d : K) * (e : K))⁻¹ ∈ S.O y
      rw [mul_inv]
      exact (S.O y).mul_mem ud ue
    intro a ha z hz
    change FrameRegular S z (((d : K) * (e : K)) • a)
    rcases Finset.mem_insert.mp ha with rfl | hat
    · rw [mul_comm,MulAction.mul_smul]
      exact (hd z hz).smul (L.regular j z hz e.property)
    · rw [MulAction.mul_smul]
      exact (he a hat z hz).smul (L.regular j z hz d.property)

/-- Set the denominator to zero off the chart. No regularity there
is required of the sampled rows. -/
theorem ChartLocality.denominator (j : J) (y : X) (B : Finset (X → W))
    (reg : ∀ b ∈ B, ∀ x i, b x i ∈ S.O x) :
    ∃ d : L.A j, (y ∈ C.U j → (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ S.O y) ∧
      (∀ z ∈ C.U j, FrameRegular S z ((d : K) • (S.g y - C.γ j))) ∧
      ∀ b ∈ B, ∀ z ∈ C.U j, FrameRegular S z ((d : K) • logCorrection S b y) := by
  classical
  by_cases hy : y ∈ C.U j
  · let t := insert (S.g y - C.γ j) (B.image (fun b => logCorrection S b y))
    have rt (r : W) (hr : r ∈ t) : FrameRegular S y r := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact L.germ j y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
      exact frame_correction_regular (reg b hb y)
    obtain ⟨d,nd,ud,hd⟩ := L.finite_fraction j y hy t rt
    refine ⟨d,fun _ => ⟨nd,ud⟩,hd _ (Finset.mem_insert_self _ _),fun b hb => hd _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
  · refine ⟨0,fun h => (hy h).elim,?_,?_⟩ <;> intros <;>
      simp only [ZeroMemClass.coe_zero,zero_smul] <;> exact FrameRegular.zero

/-- The mth powers still generate the unit ideal. -/
theorem ChartLocality.partition (j : J) (d : X → L.A j)
    (unit : ∀ y ∈ C.U j, (d y : K) ≠ 0 ∧ (d y : K)⁻¹ ∈ S.O y) :
    ∃ (s : Finset X) (c : X → L.A j), ∑ y ∈ s, (c y : K) * (d y : K) ^ m = 1 := by
  let v : X → L.A j := fun y => d y ^ m
  have top : Ideal.span (Set.range v) = ⊤ := by
    by_contra h
    obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨y,hy,avoid⟩ := L.points j M hm
    have mem : v y ∈ M := le (Ideal.subset_span (Set.mem_range_self y))
    exact avoid _ (hm.isPrime.mem_of_pow_mem m mem) (unit y hy).1 (unit y hy).2
  have e : (1 : L.A j) ∈ Submodule.span (L.A j) (Set.range v) := by
    change (1 : L.A j) ∈ Ideal.span (Set.range v)
    rw [top]
    trivial
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp e
  refine ⟨c.support,c,?_⟩
  change ∑ y ∈ c.support, c y * (d y ^ m) = 1 at hc
  have H := congrArg (L.A j).subtype hc
  simpa only [map_sum,map_mul,map_pow,map_one,Subring.subtype_apply] using H

end Ericksen.AppendixJ
