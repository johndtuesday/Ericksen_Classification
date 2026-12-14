import Ericksen.SectionLengthDistance
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Given global two-sided comparison, the specific intrinsic length
distance defines a complete metric with the original plane topology. -/
theorem complete_section_length_metric {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (speed : ∀ x v,a*‖v‖≤sectionSpeed P x v ∧ sectionSpeed P x v≤b*‖v‖) :
    ∃ m : MetricSpace (ℝ × ℝ),m.dist=sectionLengthDist P ∧
      m.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (ℝ × ℝ)) ∧ @CompleteSpace _ m.toUniformSpace := by
  let D:=sectionLengthDist P
  obtain ⟨bound,self,symm,tri⟩:=section_distance_laws reg ha speed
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

/-- The full intrinsic-metric conclusion for a uniformly immersed C¹ plane.
The infimum of curve lengths is comparable to ordinary distance and its
metric space is complete, with precisely the original topology. -/
def completeSectionMetric (P : ℝ × ℝ → V) : Prop :=
  (∃ a b : ℝ,0<a ∧ 0<b ∧ ∀ x y,a*dist x y≤sectionLengthDist P x y ∧ sectionLengthDist P x y≤b*dist x y) ∧
  ∃ m : MetricSpace (ℝ × ℝ),m.dist=sectionLengthDist P ∧
    m.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (ℝ × ℝ)) ∧ @CompleteSpace _ m.toUniformSpace

/-- Two-sided quadratic-form bounds alone imply completeness of the
pullback length metric of a C¹ Cartesian plane map. -/
theorem complete_section_of_energy {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {c C : ℝ} (hc : 0<c)
    (energy : ∀ p h : ℝ × ℝ,let u:=fderiv ℝ P p h
      c*(h.1^2+h.2^2)≤dot u u ∧ dot u u≤C*(h.1^2+h.2^2)) : completeSectionMetric P := by
  obtain ⟨a,b,ha,hb,speeds⟩:=section_speed_comparison P hc energy
  exact ⟨⟨a,b,ha,hb,(section_distance_laws reg ha speeds).1⟩,complete_section_length_metric reg ha hb speeds⟩
end
end Ericksen.OneTwist
