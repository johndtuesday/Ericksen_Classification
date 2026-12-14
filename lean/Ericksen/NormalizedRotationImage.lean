import Ericksen.AngularCircleBound

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Joint reading at a meridian point. The material radius multiplies each
state slot according to its weight and divides the generator components. -/
def rotationReading (S : P → Vec 17) (u : P → V) (y : P) : Vec 17 × V :=
  (dilation (y 0) (S y), fun i => u y i / y 0)

/-- Fixed-spectrum finite data at a normalized mark, including zero
dilation rate in all seventeen determining equations. -/
def rotationLevel (d : V) (ω : ℝ) : Set (Vec 17 × V) :=
  {z | z.1 ∈ scaledStates d ∧ squareSum z.2 = ω^2 ∧
    motionColumns d z.1 (Fin.snoc z.2 0) = 0}

theorem rotationLevel_closed (d : V) (ω : ℝ) : IsClosed (rotationLevel d ω) := by
  have sq : Continuous (squareSum (n := 3)) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  have sn : Continuous (fun v : V => (Fin.snoc v (0:ℝ) : Vec 4)) := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (continuous_const (y := (0:ℝ)) (X := V))
    | cast j => simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous fun v : V => v j)
  exact ((scaledStates_closed d).preimage continuous_fst).inter
    ((isClosed_eq (sq.comp continuous_snd) continuous_const).inter
      (isClosed_eq ((motionColumns_continuous d).comp
        (continuous_fst.prodMk (sn.comp continuous_snd))) continuous_const))

/-- Bounding the brackets suffices to compactify the entire normalized
state together with the generator. This includes zero angular speed. -/
theorem compact_rotation_band (d : V) (iso : IsolatedBrackets d) (ω : ℝ) {M : ℝ} (hm : 0≤M) :
    IsCompact {z : Vec 17 × V | z∈rotationLevel d ω ∧ ‖brackets z.1‖≤M} := by
  have br : Continuous (fun z : Vec 17 × V => brackets z.1) := continuous_pi fun j =>
    (continuous_apply (into17 (into15 j))).comp continuous_fst
  apply ((compact_bracket_band d iso M hm).prod (isCompact_closedBall (0:V) |ω|)).of_isClosed_subset
    ((rotationLevel_closed d ω).inter (isClosed_le br.norm continuous_const))
  rintro z ⟨⟨s,sq,_⟩,bound⟩
  refine ⟨⟨s,bound⟩,?_⟩
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg ω)).2
  intro j
  have le := Finset.single_le_sum (f := fun i => (z.2 i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  change (z.2 j)^2 ≤ squareSum z.2 at le
  rw [sq] at le
  exact (sq_le_sq.mp le)

/-- The circle estimate supplies one compact band for the whole image.
Every closure point retains the speed and every determining equation. -/
theorem compact_normalized_rotation_image (d : V) (c : CircleGeometry) (ω : ℝ)
    (S : P → Vec 17) (u : P → V) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d)
    (read : ∀ y : P, 0<y 0 → S y∈scaledStates d ∧ squareSum (rotationReading S u y).2=ω^2 ∧
      motionColumns d (rotationReading S u y).1 (Fin.snoc (rotationReading S u y).2 0)=0 ∧
      ∃ (a : CircleReadings d c) (t : ℝ), a.bracket t=‖brackets (rotationReading S u y).1‖) :
    let K := closure (rotationReading S u '' {y | 0<y 0})
    IsCompact K ∧ K ⊆ rotationLevel d ω := by
  obtain ⟨M,hm,bound⟩ := angular_closed_circle_bound d iso pos inj c
  have comp := compact_rotation_band d iso ω hm.le
  have sub : rotationReading S u '' {y | 0<y 0} ⊆
      {z | z∈rotationLevel d ω ∧ ‖brackets z.1‖≤M} := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨s,sq,ker,a,t,br⟩ := read y hy
    exact ⟨⟨scaledStates_dilate s hy,sq,ker⟩,br ▸ (bound a t).le⟩
  have closedSub := closure_minimal sub comp.isClosed
  exact ⟨comp.of_isClosed_subset isClosed_closure closedSub,fun _ hz => (closedSub hz).1⟩

end
end Ericksen.Plane
