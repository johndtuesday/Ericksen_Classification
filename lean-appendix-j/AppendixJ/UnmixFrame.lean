import AppendixJ.UnmixSections
import AppendixJ.JetComponents

/-! Both ends of every axis reduce to the zero of a finite chart.
The line conclusion below is precisely what the independent cut excludes. -/
namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {s u : ℝ}

/-- Once one point of the line is known to lie outside the prime,
the four sections give the bound. Here the independent cut supplies it. -/
theorem bound_of_independent (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1)
    (su : s ≠ u) {I : Ideal P} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I)
    (hit : cylinderPoint 0 ∈ zeroLocus I) (fixed : IndependentData I) :
    Algebra.trdeg ℂ (P ⧸ I) ≤ 3 := by
  by_contra! large
  exact (not_le_of_gt large) (component_bound hs hu s1 u1 su inc hit
    (independent_outside large fixed))

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
    {a b : ℂ}

theorem planar (nz : a ≠ 0 ∨ b ≠ 0) (unmixed : a = 0 ∨ b = 0) (hit : F.cyl 2 a b) :
    ∃ G : LabelFrame A, (G = F ∨ G = F.change false) ∧
      cylinderPoint 0 ∈ zeroLocus G.relations := by
  rcases unmixed with rfl | rfl
  · have nb := nz.resolve_left (by simp)
    exact ⟨F,.inl rfl,by simpa using F.chart_hit hit nb⟩
  · have na := nz.resolve_right (by simp)
    exact ⟨F.change false,.inr rfl,by
      simpa using (F.change false).chart_hit (F.exchange hit) (neg_ne_zero.mpr na)⟩

theorem chart {m : Fin 3} (nz : a ≠ 0 ∨ b ≠ 0) (unmixed : a = 0 ∨ b = 0)
    (hit : F.cyl m a b) :
    ∃ G : LabelFrame A, F.charts G ∧ cylinderPoint 0 ∈ zeroLocus G.relations := by
  have nw : -b ≠ 0 ∨ -a ≠ 0 := by simpa using nz.symm
  have uw : -b = 0 ∨ -a = 0 := by simpa using unmixed.symm
  fin_cases m
  · obtain ⟨G,g,p⟩ := planar (F.change true) nw uw (F.first_axis hit)
    exact ⟨G,by unfold LabelFrame.charts; tauto,p⟩
  · obtain ⟨G,g,p⟩ := planar ((F.change false).change true) nw uw
      ((F.change false).first_axis (F.second_axis hit))
    exact ⟨G,by unfold LabelFrame.charts; tauto,p⟩
  · obtain ⟨G,g,p⟩ := planar F nz unmixed hit
    exact ⟨G,by unfold LabelFrame.charts; tauto,p⟩

/-- An oversized frame with an unmixed incidence must contain the
entire line in one of its charts. This statement is uniform in the axis
and uses no section data as a hypothesis. -/
theorem whole_line [IsDomain A] (full : F.full) (pos : F.positive)
    (large : 3 < Algebra.trdeg ℂ A) {m : Fin 3} (nz : a ≠ 0 ∨ b ≠ 0)
    (unmixed : a = 0 ∨ b = 0) (hit : F.cyl m a b) :
    ∃ G : LabelFrame A, F.charts G ∧ ∀ t : ℂ, cylinderPoint t ∈ zeroLocus G.relations := by
  obtain ⟨G,rel,atZero⟩ := chart F nz unmixed hit
  obtain ⟨x,y,p,q,hx,hy,x1,y1,xy⟩ := G.normalize (F.chart_positive pos rel)
  letI := G.relations_prime
  rw [← (G.presentation (F.chart_full full rel)).trdeg_eq] at large
  refine ⟨G,rel,fun t => ?_⟩
  by_contra missing
  exact (not_le_of_gt large) (component_bound hx hy x1 y1 xy
    (Jet.normalized_le G p q) atZero ⟨t,missing⟩)

end
end Ericksen.AppendixJ.Unmixed
