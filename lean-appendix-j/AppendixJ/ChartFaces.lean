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
variable [Algebra ℂ K] (D : ChartWeights C)
local notation "F" => (J → X → W)

/-- The anchor is at a selected vertex. Both terms can be chart rows,
raw readings, or regular perturbations cleared by the same denominators. -/
theorem ChartWeights.anchor_mem (a : I → F) (b : F)
    (ha : ∀ i, D.admissible (a i)) (hb : D.admissible b) (f : I → J) (k : I)
    (z : V) : D.P.average z (rowVolume (fun i x =>
      a i (f i) (x (f i)) - b (f k) (x (f k)))) ∈ C.extensions := by
  have miss : ∃ q : J, ∀ i, f i ≠ q := by
    by_contra! onto
    have le := Fintype.card_le_of_surjective f onto
    simp only [Fintype.card_fin] at le
    omega
  obtain ⟨q,hq⟩ := miss
  apply D.P.average_mem C.extensions (q := q)
  · intro x y eq
    have same (i : I) := eq (f i) (hq i)
    simp only [rowVolume,same]
  intro x
  refine Submodule.subset_span ⟨q,?_⟩
  intro u hu
  let t := Finset.univ.erase q
  have hz : ∀ j ∈ t, u ∈ C.U j := fun j h => hu j (Finset.mem_erase.mp h).1
  have used (i : I) : f i ∈ t := Finset.mem_erase.mpr ⟨hq i,Finset.mem_univ _⟩
  exact D.weighted_det (Matrix.of (fun i => a i (f i) (x (f i)) -
    b (f k) (x (f k)))) t x u hz
      (fun i => D.clear_difference (ha i) hb t x u hz (used i) (used k))

/-- The first sampling identity. -/
theorem ChartWeights.face_mem (z : V) (k : I) (f : I → J) (b : I → X → W)
    (h : ∀ i, D.clears (b i)) :
    D.P.average z (rowVolume (faceRows S k f b)) ∈ C.extensions :=
  D.anchor_mem (fun i _ => scaleForm S (b i)) (fun _ => S.g)
    (fun i => D.corrected (h i)) D.reading f k z

/-- Expand the edges relative to the fixed chart row at p. -/
theorem ChartWeights.expand_edges (z : V) (a : I → F) (ha : ∀ i, D.admissible (a i))
    (k : I) (p : J) (s : Finset I) (out : k ∉ s) (r : R)
    (fixed : r k = fun x => a k p (x p) - C.γ p)
    (edge : ∀ i ∈ s, r i = fun x =>
      a i i.succ (x i.succ) - a i i.castSucc (x i.castSucc))
    (done : ∀ i ∉ s, ∃ q, r i = fun x => a i q (x q) - C.γ p) :
    D.P.average z (rowVolume r) ∈ C.extensions := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    choose t ht using fun i => done i (by simp)
    let f : I → J := Function.update t k p
    have fk : f k = p := Function.update_self ..
    have e : r = fun i x => a i (f i) (x (f i)) - C.γ (f k) := by
      funext i
      rw [fk]
      by_cases hi : i = k
      · subst i
        rw [fk,fixed]
      · rw [ht i,show f i = t i from Function.update_of_ne hi _ _]
    rw [e]
    exact D.anchor_mem a (fun j _ => C.γ j) ha D.reference f k z
  | @insert i s hi ih =>
    have ks : k ∉ s := fun h => out (Finset.mem_insert_of_mem h)
    have ki : k ≠ i := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    let v : J → V → W := fun q x => a i q (x q) - C.γ p
    have step (q : J) :
        D.P.average z (rowVolume (Function.update r i (v q))) ∈ C.extensions := by
      apply ih ks
      · rw [Function.update_of_ne ki,fixed]
      · intro j hj
        have ji : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne ji,edge _ (Finset.mem_insert_of_mem hj)]
      · intro j hj
        by_cases ji : j = i
        · subst j
          exact ⟨q,Function.update_self ..⟩
        · rw [Function.update_of_ne ji]
          exact done _ (fun h => hj ((Finset.mem_insert.mp h).resolve_left ji))
    have e : r i = v i.succ - v i.castSucc := by
      rw [edge i (Finset.mem_insert_self _ _)]
      funext x
      simp only [v,Pi.sub_apply,sub_sub_sub_cancel_right]
    rw [rowVolume_split r i _ _ e,map_sub]
    exact C.extensions.sub_mem (step _) (step _)

end Ericksen.AppendixJ
