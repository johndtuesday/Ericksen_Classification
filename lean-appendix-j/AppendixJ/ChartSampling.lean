import AppendixJ.ChartDenominators
import AppendixJ.ChartVolume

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

theorem ChartLocality.weights (L : ChartLocality C) (B : Finset (X → W))
    (reg : ∀ b ∈ B, ∀ x i, b x i ∈ S.O x) :
    ∃ D : ChartWeights C, ∀ b ∈ B, D.clears b := by
  choose d hd using fun j y => L.denominator j y B reg
  choose s c hc using fun j => L.partition j (d j) (fun y => (hd j y).1)
  let P : VertexWeights J X K := ⟨s,fun j y => (c j y : K) * (d j y : K) ^ m,hc⟩
  let D : ChartWeights C :=
    { P := P
      c := fun j y => c j y
      d := fun j y => d j y
      weight := fun _ _ => rfl
      regular := fun j y z hz =>
        ⟨L.regular j z hz (c j y).property,L.regular j z hz (d j y).property⟩
      move := fun j y => (hd j y).2.1 }
  exact ⟨D,fun b hb j y => (hd j y).2.2 b hb⟩

variable [Algebra ℂ K]

/-- Choose representatives only for the finite family being tested.
The same partition must serve every occurrence of every row. -/
theorem ChartLocality.sample (L : ChartLocality C) (z : V) (t : Finset (V → K))
    (ht : ∀ u ∈ t, IsScaleFace S u) :
    ∃ D : ChartWeights C,
      D.P.average z (fun x => (mixedCup (fun _ => S.g) x).det) - C.volume ∈ C.extensions ∧
      ∀ u ∈ t, D.P.average z u ∈ C.extensions := by
  classical
  choose k f b hb using fun u : ↥t => show ∃ (k : I) (f : I → J) (b : I → X → W),
    (∀ i x j, b i x j ∈ S.O x) ∧ u.val = rowVolume (faceRows S k f b) from ht u u.property
  let B := Finset.univ.image (fun p : ↥t × I => b p.1 p.2)
  have reg (a : X → W) (ha : a ∈ B) : ∀ x i, a x i ∈ S.O x := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hb p.1).1 p.2
  obtain ⟨D,hd⟩ := L.weights B reg
  refine ⟨D,D.raw_mem z,fun u hu => ?_⟩
  let v : ↥t := ⟨u,hu⟩
  have eq : u = rowVolume (faceRows S (k v) (f v) (b v)) := (hb v).2
  rw [eq]
  exact D.face_mem z _ _ _ (fun i => hd _ (Finset.mem_image.mpr
    ⟨(v,i),Finset.mem_univ _,rfl⟩))

/-- The scale trace follows from chart locality and nonvanishing in
the quotient by forms extending over an omitted divisor. -/
theorem scale_trace_of_charts (L : ChartLocality C) (h : C.volume ∉ C.extensions) :
    Nonempty (ScaleTrace S) := by
  obtain ⟨M,hM,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal (L.A 0)) bot_ne_top
  obtain ⟨x,_,_⟩ := L.points 0 M hM
  apply scale_trace_of_finite_tests S C.extensions C.volume h
  intro t ht
  obtain ⟨D,a,b⟩ := L.sample (fun _ => x) t ht
  exact ⟨D.P.average (fun _ => x),a,b⟩

theorem scale_top_of_charts (L : ChartLocality C) (h : C.volume ∉ C.extensions) :
    ScaleTop S := by
  obtain ⟨T⟩ := scale_trace_of_charts L h
  exact scale_top_of_trace T

end Ericksen.AppendixJ
