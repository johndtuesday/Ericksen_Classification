import Ericksen.InwardPressureQuadratic

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- A continuous real curve constrained by a fixed nonzero quadratic in one
variable is locally constant, including at repeated roots and in the linear case. -/
theorem inward_root_germ {A B C j : ℝ} {f : ℝ → ℝ} (cont : ContinuousAt f j)
    (nz : A≠0 ∨ B≠0 ∨ C≠0) (root : ∀ᶠ i in 𝓝 j,A*(f i)^2+B*f i+C=0) :
    ∀ᶠ i in 𝓝 j,f i=f j := by
  have base := root.self_of_nhds
  have product := root.mono fun i h => (show (f i-f j)*(A*(f i+f j)+B)=0 by linear_combination h-base)
  by_cases single : A*(f j+f j)+B=0
  · have ha : A≠0 := by
      intro z
      rw [z,zero_mul,zero_add] at single
      rcases nz with h|h|h
      · exact h z
      · exact h single
      · exact h (by simpa only [z,single,zero_mul,zero_add] using base)
    filter_upwards [product] with i h
    rcases mul_eq_zero.mp h with t|t
    · exact sub_eq_zero.mp t
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show A*(f i-f j)=0 by linear_combination t-single)).resolve_left ha)
  · have near : ∀ᶠ i in 𝓝 j,A*(f i+f j)+B≠0 :=
      (((cont.add_const _).const_mul _).add_const _).eventually_ne single
    filter_upwards [product,near] with i h ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ne)

/-- In a chart where the second mode is nonzero, the ratio of the two measured
amplitudes is locally constant along the quadratic cone. -/
theorem inward_binary_chart {A B C j : ℝ} {E b : ℝ → ℝ} (nz : A≠0 ∨ B≠0 ∨ C≠0)
    (ce : ContinuousAt E j) (cb : ContinuousAt b j) (bj : b j≠0)
    (law : ∀ᶠ i in 𝓝 j,A*(E i)^2+B*E i*b i+C*(b i)^2=0) :
    ∀ᶠ i in 𝓝 j,E i=(b i/b j)*E j := by
  have ratios := inward_root_germ (ce.div cb bj) nz (by
    filter_upwards [law,cb.eventually_ne bj] with i h ne
    change A*(E i/b i)^2+B*(E i/b i)+C=0
    field_simp [ne]
    linear_combination b i*h)
  filter_upwards [ratios,cb.eventually_ne bj] with i eq ne
  change E i/b i=E j/b j at eq
  field_simp [ne,bj] at eq ⊢
  linarith only [eq]

/-- Every nonzero analytic arc of a nonzero binary quadratic lies locally on
one fixed line. Its scale is an analytic function equal to one at the base label. -/
theorem inward_binary_direction {u : ℝ×ℝ×ℝ} (nz : u≠0) {f : ℝ → ℝ×ℝ} {j : ℝ}
    (af : AnalyticAt ℝ f j) (nonzero : f j≠0) (law : ∀ᶠ i in 𝓝 j,inwardBinaryForm u (f i).1 (f i).2=0) :
    ∃ σ : ℝ → ℝ,AnalyticAt ℝ σ j ∧ σ j=1 ∧ ∀ᶠ i in 𝓝 j,f i=σ i • f j := by
  have coeff : u.1≠0 ∨ u.2.1≠0 ∨ u.2.2≠0 := by
    by_contra! h; exact nz (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have f₁ := analyticAt_fst.comp af
  have f₂ := analyticAt_snd.comp af
  by_cases h : (f j).2=0
  · have n : (f j).1≠0 := fun t => nonzero (Prod.ext t h)
    have eq := inward_binary_chart (A:=u.2.2) (B:=u.2.1) (C:=u.1) (by tauto) f₂.continuousAt f₁.continuousAt n
      (law.mono fun i hi => by dsimp only [Function.comp_apply]; unfold inwardBinaryForm at hi; linear_combination hi)
    refine ⟨fun i => (f i).1/(f j).1,f₁.div analyticAt_const n,div_self n,?_⟩
    filter_upwards [eq] with i e
    exact Prod.ext (by change (f i).1=(f i).1/(f j).1*(f j).1; field_simp) e
  · have eq := inward_binary_chart coeff f₁.continuousAt f₂.continuousAt h law
    refine ⟨fun i => (f i).2/(f j).2,f₂.div analyticAt_const h,div_self h,?_⟩
    filter_upwards [eq] with i e
    exact Prod.ext e (by change (f i).2=(f i).2/(f j).2*(f j).2; field_simp)

end
end Ericksen.Plane.CylinderModes
