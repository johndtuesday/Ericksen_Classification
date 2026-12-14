import Ericksen.WeightedSliceDimension
import Ericksen.PhysicalStateFibers

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Frame Phase Meridian Cartesian Compatibility MvPolynomial
open scoped ContDiff

/-- The sign of the selected slot on this chart, expressed in real coordinates. -/
def pivotSign (j : Fin 17) (S : Vec 17) : ℝ := if 0<S j then 1 else -1

/-- On a neighborhood of a nonzero pivot the selected coordinate of the
weighted chart is exactly the same signed unit as at the base. -/
theorem selected_sign_near (j : Fin 17) (S : Vec 17) (nz : S j≠0) :
    ∀ᶠ q in 𝓝 S,projectiveSlice j q j=pivotSign j S := by
  have c : ContinuousAt (fun x : Vec 17 => x j) S := (continuous_apply j).continuousAt
  rcases lt_or_gt_of_ne nz with h|h
  · filter_upwards [c.eventually (gt_mem_nhds h)] with q hq
    rw [projective_selected_slot _ _ hq.ne,abs_of_neg hq,pivotSign,if_neg (not_lt.mpr h.le)]
    rw [div_neg,div_self hq.ne]
  · filter_upwards [c.eventually (lt_mem_nhds h)] with q hq
    rw [projective_selected_slot _ _ hq.ne',abs_of_pos hq,div_self hq.ne',pivotSign,if_pos h]

/-- Every normalized state on one actual Cartesian neighborhood satisfies
all complex weighted compatibility equations and the fixed signed pivot.
Complex orbit membership is proved at each nearby state. -/
theorem physical_signed_section_germ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {j : Fin 17} (nz : f.state j≠0) :
    ∀ᶠ z in 𝓝 f.point,(fun i => (projectiveSlice j (chartMeridianState f z) i : ℂ))∈
      compatibleSignedSection d j (pivotSign j f.state : ℂ) := by
  obtain ⟨U,mark,_,_,sys⟩ := f.system pos inj
  have c : ContinuousAt (chartMeridianState f) f.point := (sys.state_smooth mark).continuousAt
  filter_upwards [sys.op.mem_nhds mark,c.tendsto.eventually (selected_sign_near j f.state nz)] with z hz sg
  refine ⟨?_,congrArg Complex.ofReal sg⟩
  let S := chartMeridianState f z
  have base : (fun i => (S i : ℂ))∈compatibleStateCone d := by
    intro a p hp
    have eq : stateOrbitPolynomial S p=0 := by
      apply polynomial_eq_on_positive_scales
      intro n
      have h := sys.state_mem_scaled hz ((n:ℝ)+1) (by positivity) p hp
      rw [state_orbit_evaluation,Polynomial.eval_zero]
      simpa [S,stateOrbitPoint,dilation] using h
    change eval (stateOrbitPoint S a) p=0
    rw [←state_orbit_evaluation,eq,Polynomial.eval_zero]
  intro b
  let r := Real.exp (-Real.log |S j| / (weight j : ℝ))
  have h := base (b*(r:ℂ))
  simpa [projectiveSlice,dilation,S,r,mul_pow,mul_assoc] using h

/-- Any complex point set containing the normalized physical germ has
both Krull dimension and transcendence degree at least two, including
when the marked state is singular in the algebraic closure. -/
theorem physical_surface_dimension_lower {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) {j : Fin 17} (nz : f.state j≠0) (W : Set (Fin 17 → ℂ))
    (contains : ∀ᶠ z in 𝓝 f.point,(fun i => (projectiveSlice j (chartMeridianState f z) i : ℂ))∈W) :
    2≤Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W) ∧
    2≤ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W) := by
  have rk := (twisting_projective_rank_neighborhood f pos inj h nz).self_of_nhds.1
  have td := real_state_image_dimension (vanishingIdeal W) _ _ (physical_projective_smooth pos inj nz) rk
    (contains.mono fun z hz Q hQ => hQ _ hz)
  refine ⟨by simpa using td,?_⟩
  by_contra! small
  have one := WithBot.lt_add_one_iff (m:=1) |>.mp (by simpa using small)
  have cap := affine_ring_trdeg_bound (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W) 1 one
  exact (by norm_num : ¬(2:Cardinal.{0})≤1) (td.trans cap)

/-- Under the fixed-spectrum dimension bound, every subset of the signed
compatible section containing the actual normalized germ has complex
closure of Krull dimension and transcendence degree exactly two. -/
theorem physical_surface_dimension_exact {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) (bound : DimensionBound d) {j : Fin 17} (nz : f.state j≠0)
    (W : Set (Fin 17 → ℂ)) (sub : W⊆compatibleSignedSection d j (pivotSign j f.state : ℂ))
    (contains : ∀ᶠ z in 𝓝 f.point,(fun i => (projectiveSlice j (chartMeridianState f z) i : ℂ))∈W) :
    ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W)=2 ∧
    Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W)=2 := by
  have unit : (pivotSign j f.state : ℂ)≠0 := by unfold pivotSign; split <;> norm_num
  have up := signed_section_dimension_upper d bound j unit W sub
  obtain ⟨td,lo⟩ := physical_surface_dimension_lower f pos inj h nz W contains
  exact ⟨le_antisymm up lo,le_antisymm (affine_ring_trdeg_bound _ 2 up) td⟩

/-- At every available pivot there is a single open Cartesian neighborhood
such that the actual normalized image of every smaller neighborhood has
complex Zariski closure of dimension two under the given upper bound. -/
theorem twisting_surface_on_every_neighborhood {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (h : TwistingPurePair f) (bound : DimensionBound d) {j : Fin 17} (nz : f.state j≠0) :
    let F := fun z i => (projectiveSlice j (chartMeridianState f z) i : ℂ)
    ∃ U : Set V,IsOpen U ∧ f.point∈U ∧ ∀ N∈𝓝 f.point,N⊆U →
      ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (F '' N))=2 ∧
      Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal (F '' N))=2 := by
  intro F
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (physical_signed_section_germ f pos inj nz)
  refine ⟨U,op,mem,?_⟩
  intro N nh withinU
  apply physical_surface_dimension_exact f pos inj h bound nz
  · rintro _ ⟨z,hz,rfl⟩; exact sub (withinU hz)
  · exact Filter.mem_of_superset nh fun z hz => ⟨z,hz,rfl⟩

end
end Ericksen.Plane
