import Ericksen.KillingQuotientLengths
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Lengths of finite piecewise C¹ paths for the pullback metric. Smooth
pieces can be traversed in either direction and concatenation adds lengths. -/
inductive KillingWalk (P : ℝ × ℝ → V) : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → Prop where
  | stationary (x) : KillingWalk P x x 0
  | arc (f : ℝ → ℝ × ℝ) (reg : ContDiff ℝ 1 f) : KillingWalk P (f 0) (f 1) (killingArcLength P f)
  | reverse {x y L} : KillingWalk P x y L → KillingWalk P y x L
  | append {x y z L M} : KillingWalk P x y L → KillingWalk P y z M → KillingWalk P x z (L+M)

/-- Intrinsic distance is the infimum of lengths of piecewise C¹ arcs
in the parameter plane, measured with the normalized Killing Gram metric. -/
def killingLengthDist (P : ℝ × ℝ → V) (x y : ℝ × ℝ) :=
  sInf {L : ℝ | KillingWalk P x y L}

/-- The lower speed bound controls the endpoint separation of each finite
piecewise C¹ path, including reversed and concatenated pieces. -/
theorem killing_walk_lower {P : ℝ × ℝ → V} (reg : Continuous P) {a : ℝ} (ha : 0≤a)
    (lower : ∀ x v,a*‖v‖≤killingPlaneSpeed P x v) {x y L} (walk : KillingWalk P x y L) :
    a*dist x y≤L := by
  induction walk with
  | stationary => simp
  | arc f hf => exact killing_arc_distance_lower reg hf ha lower
  | reverse _ ih => rwa [dist_comm]
  | append h₁ h₂ l r =>
    exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) ha).trans
      (by rw [mul_add];exact add_le_add l r)

/-- Two-sided global comparison of the intrinsic distance, with symmetry,
zero on the diagonal, and the triangle inequality for the actual infimum. -/
theorem killing_distance_laws {P : ℝ × ℝ → V} (reg : Continuous P) {a b : ℝ} (ha : 0<a)
    (speed : ∀ x v,a*‖v‖≤killingPlaneSpeed P x v ∧ killingPlaneSpeed P x v≤b*‖v‖) :
    (∀ x y,a*dist x y≤killingLengthDist P x y ∧ killingLengthDist P x y≤b*dist x y) ∧
    (∀ x,killingLengthDist P x x=0) ∧ (∀ x y,killingLengthDist P x y=killingLengthDist P y x) ∧
    ∀ x y z,killingLengthDist P x z≤killingLengthDist P x y+killingLengthDist P y z := by
  let costs (x y : ℝ × ℝ):={L : ℝ|KillingWalk P x y L}
  have low (x y L) (h : L∈costs x y) :=killing_walk_lower reg ha.le (fun x v=>(speed x v).1) h
  have bounded (x y) : BddBelow (costs x y):=⟨a*dist x y,low x y⟩
  have segment (x y) : ∃ L∈costs x y,L≤b*dist x y := by
    obtain ⟨f,hf,hx,hy,h⟩:=killing_straight_arc reg (fun x v=>(speed x v).2) x y
    exact ⟨_,hx ▸ hy ▸ KillingWalk.arc f hf,h⟩
  have ne (x y) : (costs x y).Nonempty :=(segment x y).imp fun _ h=>h.1
  have cmp (x y) : a*dist x y≤killingLengthDist P x y ∧ killingLengthDist P x y≤b*dist x y := by
    obtain ⟨L,w,up⟩:=segment x y
    exact ⟨le_csInf (ne x y) (low x y),(csInf_le (bounded x y) w).trans up⟩
  refine ⟨cmp,fun x=>le_antisymm (by simpa using (cmp x x).2) (by simpa using (cmp x x).1),?_,?_⟩
  · intro x y
    exact congrArg sInf (Set.ext fun _=>Iff.intro KillingWalk.reverse KillingWalk.reverse)
  · intro x y z
    by_contra! h
    let e:=(killingLengthDist P x z-(killingLengthDist P x y+killingLengthDist P y z))/3
    have pos : 0<e:=by dsimp [e];linarith
    obtain ⟨l,hl,el⟩:=exists_lt_of_csInf_lt (ne x y) (lt_add_of_pos_right (killingLengthDist P x y) pos)
    obtain ⟨m,hm,em⟩:=exists_lt_of_csInf_lt (ne y z) (lt_add_of_pos_right (killingLengthDist P y z) pos)
    have up : killingLengthDist P x z≤l+m:=csInf_le (bounded x z) (KillingWalk.append hl hm)
    dsimp only [e] at el em
    linarith

/-- Given global two-sided comparison, the specific intrinsic length
distance defines a complete metric with the original plane topology. -/
theorem complete_killing_length_metric {P : ℝ × ℝ → V} (reg : Continuous P) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (speed : ∀ x v,a*‖v‖≤killingPlaneSpeed P x v ∧ killingPlaneSpeed P x v≤b*‖v‖) :
    ∃ m : MetricSpace (ℝ × ℝ),m.dist=killingLengthDist P ∧
      m.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (ℝ × ℝ)) ∧ @CompleteSpace _ m.toUniformSpace := by
  let D:=killingLengthDist P
  obtain ⟨bound,self,symm,tri⟩:=killing_distance_laws reg ha speed
  have comp (s : Set (ℝ × ℝ)) : IsOpen s ↔ ∀ x∈s,∃ e>0,∀ y,D x y<e → y∈s := by
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨r,hr,inc⟩:=h x hx
      refine ⟨a*r,mul_pos ha hr,fun y hy=>inc ?_⟩
      rw [Metric.mem_ball,dist_comm]
      exact lt_of_mul_lt_mul_left ((bound x y).1.trans_lt hy) ha.le
    · intro h x hx
      obtain ⟨e,he,inc⟩:=h x hx
      refine ⟨e/b,div_pos he hb,fun y hy=>inc y ((bound x y).2.trans_lt ?_)⟩
      rw [Metric.mem_ball,dist_comm] at hy
      exact (mul_comm b _).trans_lt ((lt_div_iff₀ hb).mp hy)
  let m:=MetricSpace.ofDistTopology D self symm tri comp (fun x y eq=>by
    have h:=(bound x y).1
    change a*dist x y≤D x y at h
    rw [eq] at h
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right h ha))
  have limit (u : ℕ → ℝ × ℝ) (cauchy : ∀ e>0,∃ N,∀ i≥N,∀ j≥N,D (u i) (u j)<e) :
      ∃ p,Tendsto u atTop (𝓝 p) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨N,h⟩:=cauchy (a*e) (mul_pos ha he)
    exact ⟨N,fun i hi j hj=>lt_of_mul_lt_mul_left (((bound _ _).1).trans_lt (h i hi j hj)) ha.le⟩
  refine ⟨m,rfl,rfl,?_⟩
  letI : MetricSpace (ℝ × ℝ):=m
  apply @Metric.complete_of_cauchySeq_tendsto _ m.toPseudoMetricSpace
  intro u hu
  exact limit u ((@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ u).mp hu)

end
end Ericksen.OneTwist
