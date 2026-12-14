import Ericksen.SectionArcLength
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Lengths of finite piecewise C¹ paths for the pullback metric. Smooth
pieces can be traversed in either direction and concatenation adds lengths. -/
inductive SectionWalk (P : ℝ × ℝ → V) : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → Prop where
  | stationary (x) : SectionWalk P x x 0
  | arc (f : ℝ → ℝ × ℝ) (reg : ContDiff ℝ 1 f) : SectionWalk P (f 0) (f 1) (sectionArcLength P f)
  | reverse {x y L} : SectionWalk P x y L → SectionWalk P y x L
  | append {x y z L M} : SectionWalk P x y L → SectionWalk P y z M → SectionWalk P x z (L+M)

/-- Intrinsic distance is the infimum of lengths of piecewise C¹ arcs
in the parameter plane, measured with the pullback of the sphere metric. -/
def sectionLengthDist (P : ℝ × ℝ → V) (x y : ℝ × ℝ) :=
  sInf {L : ℝ | SectionWalk P x y L}

/-- The lower speed bound controls the endpoint separation of each finite
piecewise C¹ path, including reversed and concatenated pieces. -/
theorem section_walk_lower {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {a : ℝ} (ha : 0≤a)
    (lower : ∀ x v,a*‖v‖≤sectionSpeed P x v) {x y L} (walk : SectionWalk P x y L) :
    a*dist x y≤L := by
  induction walk with
  | stationary => simp
  | arc f hf => exact section_arc_distance_lower reg hf ha lower
  | reverse _ ih => rwa [dist_comm]
  | append h₁ h₂ l r =>
    exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) ha).trans
      (by rw [mul_add];exact add_le_add l r)

/-- Two-sided global comparison of the intrinsic distance, with symmetry,
zero on the diagonal, and the triangle inequality for the actual infimum. -/
theorem section_distance_laws {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {a b : ℝ} (ha : 0<a)
    (speed : ∀ x v,a*‖v‖≤sectionSpeed P x v ∧ sectionSpeed P x v≤b*‖v‖) :
    (∀ x y,a*dist x y≤sectionLengthDist P x y ∧ sectionLengthDist P x y≤b*dist x y) ∧
    (∀ x,sectionLengthDist P x x=0) ∧ (∀ x y,sectionLengthDist P x y=sectionLengthDist P y x) ∧
    ∀ x y z,sectionLengthDist P x z≤sectionLengthDist P x y+sectionLengthDist P y z := by
  let costs (x y : ℝ × ℝ):={L : ℝ|SectionWalk P x y L}
  have low (x y L) (h : L∈costs x y) :=section_walk_lower reg ha.le (fun x v=>(speed x v).1) h
  have bounded (x y) : BddBelow (costs x y):=⟨a*dist x y,low x y⟩
  have segment (x y) : ∃ L∈costs x y,L≤b*dist x y := by
    obtain ⟨f,hf,hx,hy,h⟩:=section_straight_arc reg (fun x v=>(speed x v).2) x y
    exact ⟨_,hx ▸ hy ▸ SectionWalk.arc f hf,h⟩
  have ne (x y) : (costs x y).Nonempty :=(segment x y).imp fun _ h=>h.1
  have cmp (x y) : a*dist x y≤sectionLengthDist P x y ∧ sectionLengthDist P x y≤b*dist x y := by
    obtain ⟨L,w,up⟩:=segment x y
    exact ⟨le_csInf (ne x y) (low x y),(csInf_le (bounded x y) w).trans up⟩
  refine ⟨cmp,fun x=>le_antisymm (by simpa using (cmp x x).2) (by simpa using (cmp x x).1),?_,?_⟩
  · intro x y
    exact congrArg sInf (Set.ext fun _=>Iff.intro SectionWalk.reverse SectionWalk.reverse)
  · intro x y z
    by_contra! h
    let e:=(sectionLengthDist P x z-(sectionLengthDist P x y+sectionLengthDist P y z))/3
    have pos : 0<e:=by dsimp [e];linarith
    obtain ⟨l,hl,el⟩:=exists_lt_of_csInf_lt (ne x y) (lt_add_of_pos_right (sectionLengthDist P x y) pos)
    obtain ⟨m,hm,em⟩:=exists_lt_of_csInf_lt (ne y z) (lt_add_of_pos_right (sectionLengthDist P y z) pos)
    have up : sectionLengthDist P x z≤l+m:=csInf_le (bounded x z) (SectionWalk.append hl hm)
    dsimp only [e] at el em
    linarith
end
end Ericksen.OneTwist
