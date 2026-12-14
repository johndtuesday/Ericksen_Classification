import Ericksen.ScrewExteriorBounds
import Mathlib.Topology.Sequences

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Filter Set Topology Local Phase Frame Cartesian

/-- The only finite-radius errors in the normalized speed inequalities
are the constant squared pitches divided by the source squared radius. -/
theorem normalized_envelope {a b P Q l h x y : ℝ} (hx : 0<x)
    (lo : l*(a*x+P)≤b*y+Q) (hi : b*y+Q≤h*(a*x+P)) :
    l*a+(l*P-Q)/x ≤ b*(y/x) ∧ b*(y/x) ≤ h*a+(h*P-Q)/x := by
  constructor
  · rw [←mul_div_assoc,le_div_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    linarith only [lo]
  · rw [←mul_div_assoc,div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    linarith only [hi]

/-- Every convergent normalized-radius subsequence satisfies the sharp
spectral bounds with zero pitch in the limit. -/
theorem normalized_limit {a b P Q l h v : ℝ} {x y : ℕ → ℝ}
    (escape : Tendsto x atTop atTop)
    (tests : ∀ᶠ n in atTop,l*(a*x n+P)≤b*y n+Q ∧ b*y n+Q≤h*(a*x n+P))
    (lim : Tendsto (fun n=>y n/x n) atTop (𝓝 v)) : l*a≤b*v ∧ b*v≤h*a := by
  have pos := escape.eventually_gt_atTop 0
  have env : ∀ᶠ n in atTop, l*a+(l*P-Q)/x n≤b*(y n/x n) ∧ b*(y n/x n)≤h*a+(h*P-Q)/x n := by
    filter_upwards [pos,tests] with n hn hr using normalized_envelope hn hr.1 hr.2
  have endpt (u : ℝ) : Tendsto (fun n=>u*a+(u*P-Q)/x n) atTop (𝓝 (u*a)) := by
    simpa using (tendsto_const_nhds (x:=u*a)).add ((tendsto_const_nhds (x:=u*P-Q)).div_atTop escape)
  have mid := (tendsto_const_nhds (x:=b)).mul lim
  exact ⟨le_of_tendsto_of_tendsto (endpt l) mid (env.mono fun _ h=>h.1),
         le_of_tendsto_of_tendsto mid (endpt h) (env.mono fun _ h=>h.2)⟩

/-- A fixed positive compact band and a subsequential limit for squared
target radius divided by squared source radius, uniform over axial labels. -/
theorem normalized_subsequence {a b P Q l h : ℝ} (a0 : 0<a) (b0 : 0<b) (p : 0≤P) (q : 0≤Q)
    (l0 : 0<l) (h0 : 0<h) {x y : ℕ → ℝ} (escape : Tendsto x atTop atTop)
    (tests : ∀ᶠ n in atTop,l*(a*x n+P)≤b*y n+Q ∧ b*y n+Q≤h*(a*x n+P)) :
    ∃ v : ℝ, 0<v ∧ l*a≤b*v ∧ b*v≤h*a ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n=>y (φ n)/x (φ n)) atTop (𝓝 v) := by
  obtain ⟨L,c,C,hL,hc,_,band⟩ := speed_window a0 b0 p q l0 h0
  have ev : ∀ᶠ n in atTop, y n/x n ∈ Icc c C := by
    filter_upwards [escape.eventually_ge_atTop L, tests] with n hn hh
    have h:=band (x n) (y n) hn hh.1 hh.2
    exact ⟨(le_div_iff₀ (hL.trans_le hn)).mpr h.1,(div_le_iff₀ (hL.trans_le hn)).mpr h.2.1⟩
  obtain ⟨v,hv,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq' ev.frequently
  obtain ⟨l',h'⟩:=normalized_limit (x:=x∘φ) (y:=y∘φ) (escape.comp mono.tendsto_atTop)
    (mono.tendsto_atTop.eventually tests) lim
  exact ⟨v,hc.trans_le hv.1,l',h',φ,mono,lim⟩

/-- The metric coefficient in the co-moving axial direction tends to one along any sequence escaping in radius. -/
theorem metric_coefficient_limit {a P : ℝ} (a0 : 0<a) {x : ℕ → ℝ} (escape : Tendsto x atTop atTop) :
    Tendsto (fun n=>a*x n/(a*x n+P)) atTop (𝓝 1) := by
  have small : Tendsto (fun n => P/x n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop escape
  have lim : Tendsto (fun n=>a/(a+P/x n)) atTop (𝓝 (a/(a+0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add small) (by simp [a0.ne'])
  apply (show Tendsto (fun n=>a/(a+P/x n)) atTop (𝓝 1) by simpa [a0.ne'] using lim).congr'
  filter_upwards [escape.eventually_gt_atTop 0] with n pos
  have e : a+P/x n=(a*x n+P)/x n := by rw [add_div,mul_div_cancel_right₀ _ pos.ne']
  rw [e,div_div_eq_mul_div]

/-- The comparison and compactness apply to a sequence of *actual* matched frames,
even with varying axial base labels. Both axes are fixed before choosing the sequence. -/
theorem matched_normalized_subsequence {d : V} {l h : ℝ} (lo : 0<l) (bounds : ∀ i,d i∈Icc l h)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) :
    ∃ qs qt : V,s.rotation (s.field qs)=0 ∧ t.rotation (t.field qt)=0 ∧
      ∀ g : ℕ → BasedFrame d,(∀ᶠ n in atTop,forwardMatch (g n) s t) →
      let x:=fun n=>orbitRadiusSq s qs (g n).chart.base.coords
      let y:=fun n=>orbitRadiusSq t qt (g n).point
      Tendsto x atTop atTop → ∃ v : ℝ,0<v ∧ l*dot s.spin s.spin≤dot t.spin t.spin*v ∧
        dot t.spin t.spin*v≤h*dot s.spin s.spin ∧
        ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (fun n=>y (φ n)/x (φ n)) atTop (𝓝 v) := by
  obtain ⟨qs,hs,_,source⟩:=angular_speed_profile s ss
  obtain ⟨qt,ht,_,target⟩:=angular_speed_profile t ts
  refine ⟨qs,qt,hs,ht,?_⟩
  intro g matchG x y escape
  have rate (u : V) (live : u≠0) : 0<dot u u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => live (dotProduct_self_eq_zero.mp e.symm))
  have pitch (u : Generator 0) (live : u.spin≠0) : 0≤pitchSquare u :=
    div_nonneg (sq_nonneg _) (rate _ live).le
  have pos i:=lo.trans_le (bounds i).1
  apply normalized_subsequence (rate _ ss) (rate _ ts) (pitch _ ss) (pitch _ ts) lo ((pos 0).trans_le (bounds 0).2) escape
  filter_upwards [matchG] with n hmatch
  simpa only [source,target,add_comm (pitchSquare s),add_comm (pitchSquare t),x,y] using
    matched_square_bounds pos bounds (g n) s t hmatch

end
end Ericksen.Plane.ScrewExterior
