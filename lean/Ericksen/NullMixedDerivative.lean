import Ericksen.NullChartMetricColumns
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Two Lorentz pairings against independent chart columns determine the
mixed derivative. Orthogonality removes the crossed logarithmic terms. -/
theorem null_mixed_from_pairings {a b c d u v s r : ℝ} (det : a*d-b*c≠0)
    (orth : a*d+b*c=0) (first : u*b+a*v=2*s*a*b) (last : u*d+c*v=2*r*c*d) :
    u=s*a+r*c ∧ v=s*b+r*d := by
  have h₀ : (u-s*a-r*c)*b+(v-s*b-r*d)*a=0 := by linear_combination first-r*orth
  have h₂ : (u-s*a-r*c)*d+(v-s*b-r*d)*c=0 := by linear_combination last-s*orth
  have x : (u-s*a-r*c)*(a*d-b*c)=0 := by linear_combination a*h₂-c*h₀
  have z : (v-s*b-r*d)*(a*d-b*c)=0 := by linear_combination d*h₀-b*h₂
  exact ⟨by linarith [(mul_eq_zero.mp x).resolve_right det],by linarith [(mul_eq_zero.mp z).resolve_right det]⟩

/-- Both developing coordinates satisfy the mixed principal-coordinate
connection equation, obtained by differentiating the two measured squared
lengths and solving the nondegenerate leaf system. -/
theorem null_mixed_developing_jets {L : Fin 3 → V → ℝ} {p t : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (h : isMovingMiddlePoleChart L t p Z K) (reg : ∀ i,AnalyticAt ℝ (L i) p) :
    let l := netLapse L 1
    ∀ᶠ y in 𝓝 p,∀ q∈[l,Z],pd 2 (pd 0 q) y=pd 2 (L 0) y*pd 0 q y+pd 0 (L 2) y*pd 2 q y := by
  intro l
  obtain ⟨al,az,_⟩ := moving_chart_readings h
  have measured := null_forward_metric_columns h
  filter_upwards [eventually_eventually_nhds.mpr measured,al.eventually_analyticAt,az.eventually_analyticAt,
    (reg 0).eventually_analyticAt,(reg 2).eventually_analyticAt] with y eq aq bz h₀ h₂
  have col (i j : Fin 3) (r : AnalyticAt ℝ (L i) y)
      (e : (fun z=>2*(pd i l z*pd i Z z)) =ᶠ[𝓝 y] poleLeafWeight L t i) :
      pd j (pd i l) y*pd i Z y+pd i l y*pd j (pd i Z) y=2*pd j (L i) y*pd i l y*pd i Z y := by
    have du := (null_partial_analytic aq i).differentiableAt
    have dv := (null_partial_analytic bz i).differentiableAt
    have prod : DifferentiableAt ℝ (fun z=>pd i l z*pd i Z z) y := du.mul dv
    have num := pd_congr e j
    rw [(null_partial_rules (f:=fun _=>(2:ℝ)) (differentiableAt_const _) prod j).2.2,
      (null_partial_rules du dv j).2.2,null_weight_derivative i j r,←e.self_of_nhds] at num
    have zero : pd j (fun _ : V=>(2:ℝ)) y=0 := by simp [pd]
    rw [zero] at num;dsimp only [l] at num ⊢;linarith
  have a := col 0 2 h₀ (eq.mono fun _ z=>z.1)
  have b := col 2 0 h₂ (eq.mono fun _ z=>z.2.1)
  rw [pd_commute aq.contDiffAt 0 2,pd_commute bz.contDiffAt 0 2] at b
  have e := eq.self_of_nhds
  have det : pd 0 l y*pd 2 Z y-pd 0 Z y*pd 2 l y≠0 := by
    rw [mul_comm (pd 0 Z y) (pd 2 l y)]
    exact e.2.2.2
  have pair := null_mixed_from_pairings det e.2.2.1 a b
  simpa using pair

end
end Ericksen.OneTwist
