import AppendixJ.ChartFaces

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
variable [Algebra ℂ K] (D : ChartWeights C)
local notation "F" => (J → X → W)

omit [Algebra ℂ K] in
theorem rowVolume_change (r t : R) (k : I) (same : ∀ i, i ≠ k → r i = t i)
    (a b : V → W) (e : r k - t k = a - b) :
    rowVolume r - rowVolume t = rowVolume (Function.update r k a) -
      rowVolume (Function.update r k b) := by
  let w := Function.update r k (r k - t k)
  have h : w k = r k - t k := Function.update_self ..
  have g : Function.update r k (t k) = t := by
    funext i
    by_cases hi : i = k
    · subst i
      exact Function.update_self ..
    · rw [Function.update_of_ne hi,same i hi]
  have u := (rowVolume_split w k _ _ h).symm.trans (rowVolume_split w k _ _ (h.trans e))
  simpa only [w,Function.update_idem,Function.update_eq_self,g] using u

/-- The row set s uses the sampled reading. The other rows use the
logarithmic frames of the projection. -/
noncomputable def ScaleCharts.hybrid (C : ScaleCharts S) (s : Finset I) : I → F :=
  fun i j y => if i ∈ s then S.g y else C.γ j

noncomputable def ScaleCharts.edges (C : ScaleCharts S) (s : Finset I) : R :=
  fun i x => C.hybrid s i i.succ (x i.succ) - C.hybrid s i i.castSucc (x i.castSucc)

omit [Algebra ℂ K] in
theorem ChartWeights.hybrid_ok (s : Finset I) (i : I) : D.admissible (C.hybrid s i) := by
  unfold ScaleCharts.hybrid
  by_cases hi : i ∈ s
  · simpa only [if_pos hi] using D.reading
  · simpa only [if_neg hi] using D.reference

theorem ChartWeights.endpoint_mem (z : V) (s : Finset I) (k : I) (hk : k ∈ s) (p : J) :
    D.P.average z (rowVolume (Function.update (C.edges s) k
      (fun x => S.g (x p) - C.γ p))) ∈ C.extensions := by
  apply D.expand_edges z _ (D.hybrid_ok s) k p (Finset.univ.erase k)
  · simp
  · simp [ScaleCharts.hybrid,hk]
  · intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rfl
  · intro i hi
    have e : i = k := by simpa using hi
    subst i
    exact ⟨p,by simp [ScaleCharts.hybrid,hk]⟩

theorem ChartWeights.one_change (z : V) (s : Finset I) (k : I) (hk : k ∉ s) :
    D.P.average z (rowVolume (C.edges (insert k s))) -
      D.P.average z (rowVolume (C.edges s)) ∈ C.extensions := by
  have same (i : I) (hi : i ≠ k) : C.edges (insert k s) i = C.edges s i := by
    funext x
    simp [ScaleCharts.edges,ScaleCharts.hybrid,hi]
  let a : J → V → W := fun j x => S.g (x j) - C.γ j
  have diff : C.edges (insert k s) k - C.edges s k = a k.succ - a k.castSucc := by
    funext x
    simp [a,ScaleCharts.edges,ScaleCharts.hybrid,hk]
    abel
  rw [← map_sub,rowVolume_change _ _ k same _ _ diff,map_sub]
  exact C.extensions.sub_mem (D.endpoint_mem z _ k (Finset.mem_insert_self _ _) _)
    (D.endpoint_mem z _ k (Finset.mem_insert_self _ _) _)

theorem ChartWeights.telescope (z : V) (s : Finset I) :
    D.P.average z (rowVolume (C.edges s)) - C.volume ∈ C.extensions := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : rowVolume (C.edges ∅) = fun _ => C.volume := by
      funext x
      simp [rowVolume,ScaleCharts.edges,ScaleCharts.hybrid,ScaleCharts.volume]
      rfl
    rw [eq,D.P.average_const,sub_self]
    exact C.extensions.zero_mem
  | @insert k s hk ih =>
    simpa only [sub_add_sub_cancel] using C.extensions.add_mem (D.one_change z s k hk) ih

/-- The second sampling identity. -/
theorem ChartWeights.raw_mem (z : V) :
    D.P.average z (fun x => (mixedCup (fun _ => S.g) x).det) - C.volume ∈ C.extensions := by
  have eq : rowVolume (C.edges Finset.univ) = fun x => (mixedCup (fun _ => S.g) x).det := by
    funext x
    simp [rowVolume,ScaleCharts.edges,ScaleCharts.hybrid]
    rfl
  rw [← eq]
  exact D.telescope z _

end Ericksen.AppendixJ
