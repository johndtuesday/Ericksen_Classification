import Ericksen.AngularSpeedRange

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian

/-- The variables x and y are squared radii, and P,Q are squared pitches.
The constants are uniform in both axial labels. -/
theorem speed_window {a b P Q l h : ℝ} (ha : 0<a) (hb : 0<b) (p : 0≤P) (q : 0≤Q)
    (hl : 0<l) (hh : 0<h) :
    ∃ L c C : ℝ, 0<L ∧ 0<c ∧ 0<C ∧ ∀ x y : ℝ, L≤x →
      l*(a*x+P)≤b*y+Q → b*y+Q≤h*(a*x+P) →
      c*x≤y ∧ y≤C*x ∧ (1/2:ℝ)≤a*x/(a*x+P) ∧ a*x/(a*x+P)≤1 := by
  let L:=max 1 (max (P/a) (2*Q/(l*a)))
  refine ⟨L,l*a/(2*b),2*h*a/b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    by positivity,by positivity,?_⟩
  intro x y hx lo hi
  have xx : 1≤x := (le_max_left _ _).trans hx
  have hp : P≤a*x := by
    have := (div_le_iff₀ ha).mp (le_trans ((le_max_left _ _).trans (le_max_right 1 _)) hx)
    linarith
  have hq : 2*Q ≤ (l*a)*x := by
    have := (div_le_iff₀ (mul_pos hl ha)).mp (le_trans ((le_max_right _ _).trans (le_max_right 1 _)) hx)
    linarith
  have ax : 0<a*x := mul_pos ha (by linarith)
  have den : 0<a*x+P := by linarith
  refine ⟨?_,?_,(le_div_iff₀ den).mpr (by linarith),(div_le_iff₀ den).mpr (by linarith)⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<2*b)]
    nlinarith only [lo,hq,mul_nonneg hl.le p]
  · rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    nlinarith only [hi,q,mul_le_mul_of_nonneg_left hp hh.le]

/-- Actual angular source and target axes and uniform exterior constants
work for every matched based frame at the fixed generators and spectrum. -/
theorem matched_exterior {d : V} {l h : ℝ} (lo : 0<l) (bounds : ∀ i,d i∈Icc l h)
    (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) :
    ∃ qs qt : V, s.rotation (s.field qs)=0 ∧ t.rotation (t.field qt)=0 ∧
      ∃ L c C : ℝ, 0<L ∧ 0<c ∧ 0<C ∧ ∀ g : BasedFrame d, forwardMatch g s t →
        let x:=orbitRadiusSq s qs g.chart.base.coords
        let y:=orbitRadiusSq t qt g.point
        let a:=dot s.spin s.spin
        L≤x → c*x≤y ∧ y≤C*x ∧ (1/2:ℝ)≤a*x/(a*x+pitchSquare s) ∧ a*x/(a*x+pitchSquare s)≤1 := by
  obtain ⟨qs,hs,_,source⟩ := angular_speed_profile s ss
  obtain ⟨qt,ht,_,target⟩ := angular_speed_profile t ts
  have rate (u : V) (live : u≠0) : 0<dot u u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun e => live (dotProduct_self_eq_zero.mp e.symm))
  have p (u : Generator 0) (live : u.spin≠0) : 0≤pitchSquare u :=
    div_nonneg (sq_nonneg _) (rate _ live).le
  have pos i := lo.trans_le (bounds i).1
  obtain ⟨L,c,C,hL,hc,hC,applyWindow⟩ := speed_window (rate _ ss) (rate _ ts) (p _ ss) (p _ ts)
    lo ((pos 0).trans_le (bounds 0).2)
  refine ⟨qs,qt,hs,ht,L,c,C,hL,hc,hC,?_⟩
  intro g push x y a hx
  obtain ⟨left,right⟩ := matched_square_bounds pos bounds g s t push
  rw [source,target] at left right
  apply applyWindow x y hx <;> simpa [x,y,add_comm] using (by first | exact left | exact right)

end
end Ericksen.Plane.ScrewExterior
