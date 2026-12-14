import AppendixJ.CylinderLabels

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1400000
open MvPolynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)
  {a b : ℂ}

/-- Relabel at most three times. The last exchange, if needed,
avoids both infinity and the exceptional square 11. -/
def LabelFrame.charts (F : LabelFrame A) (G : LabelFrame A) : Prop :=
  G = F ∨ G = F.change false ∨ G = F.change true ∨ G = (F.change true).change false ∨
    G = (F.change false).change true ∨ G = ((F.change false).change true).change false

theorem LabelFrame.finite_choice (nz : a ≠ 0 ∨ b ≠ 0) (h : F.cyl 2 a b) :
    ∃ (G : LabelFrame A) (t : ℂ), (G = F ∨ G = F.change false) ∧
      t^2 ≠ 11 ∧ cylinderPoint t ∈ zeroLocus G.relations := by
  by_cases nb : b = 0
  · have na := nz.resolve_right (not_not.mpr nb)
    refine ⟨F.change false,(-b)/(-a),Or.inr rfl,?_,(F.change false).chart_hit
      (F.exchange h) (neg_ne_zero.mpr na)⟩
    rw [nb]
    norm_num
  by_cases pole : (a/b)^2 = 11
  · have na : a ≠ 0 := by intro ha; rw [ha] at pole; norm_num at pole
    refine ⟨F.change false,(-b)/(-a),Or.inr rfl,?_,(F.change false).chart_hit
      (F.exchange h) (neg_ne_zero.mpr na)⟩
    rw [neg_div_neg_eq,← inv_div,inv_pow,pole]
    norm_num
  exact ⟨F,a/b,Or.inl rfl,pole,F.chart_hit h nb⟩

theorem LabelFrame.choose_chart (m : Fin 3) (nz : a ≠ 0 ∨ b ≠ 0) (h : F.cyl m a b) :
    ∃ (G : LabelFrame A) (t : ℂ), F.charts G ∧ t^2 ≠ 11 ∧ cylinderPoint t ∈ zeroLocus G.relations := by
  have nw : -b ≠ 0 ∨ -a ≠ 0 := by simpa using nz.symm
  fin_cases m
  · obtain ⟨G,t,g,p⟩ := (F.change true).finite_choice nw (F.first_axis h)
    exact ⟨G,t,by unfold charts; tauto,p⟩
  · have k := F.second_axis h
    obtain ⟨G,t,g,p⟩ := ((F.change false).change true).finite_choice nw ((F.change false).first_axis k)
    exact ⟨G,t,by unfold charts; tauto,p⟩
  · obtain ⟨G,t,g,p⟩ := F.finite_choice nz h
    exact ⟨G,t,by unfold charts; tauto,p⟩

theorem LabelFrame.chart_full {G : LabelFrame A} (full : F.full) (h : F.charts G) : G.full := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    repeat' first | exact full | apply LabelFrame.change_full

end
end Ericksen.AppendixJ
