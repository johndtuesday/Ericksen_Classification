import Ericksen.SharpRotationMobilities

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- A constant phase germ has zero weighted source for every mobility. -/
theorem weighted_source_of_flat_phase {M : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {x : P} {c : ℝ}
    (flat : ψ =ᶠ[𝓝 x] fun _ => c) : weightedFluxDivergence M ψ x=0 := by
  have row (i : Fin 2) : (fun y : P => (y 0)^3*quotientFlux M ψ i y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [flat.eventuallyEq_nhds] with y eq
    simp [quotientFlux,eq.fderiv_eq]
  unfold weightedFluxDivergence
  simp [Fin.sum_univ_two,(row 0).fderiv_eq,(row 1).fderiv_eq]

/-- Both pressure slopes are read at their respective physical marks. Either
the phase is constant and the germ is diagonal F5 with both slopes zero, or
the phase is nonconstant and the signed slope ratio lies in the closed interval. -/
theorem physical_rotation_pressure_alternative {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v l h : ℝ}
    (hl : 0<l) (stretch : ∀ i,d i∈Icc l h) (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v) :
    let plus := forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords
    let minus := forceSlope (inverseCoord s.chart) (axisRotation v) s.point
    (plus=0 ∧ minus=0 ∧ ∃ (i : Fin 3) (a b h₀ θ : ℝ) (ha : 0<a) (vol : a^2*(v/w)*b=1),
      ((v/w)*a)^2=d i ∧ EqOn R (fun y => a*y 0) {y | 0<y 0} ∧
      EqOn Z (fun y => b*y 1+h₀) {y | 0<y 0} ∧ EqOn ψ (fun _ => θ) {y | 0<y 0} ∧
      listedFamily s.chart (.logCylinder a (v/w) 0 b 1 ha one_pos vol)) ∨
      ((¬∃ θ : ℝ, EqOn ψ (fun _ => θ) {y | 0<y 0}) ∧
        plus≠0 ∧ minus≠0 ∧ plus*minus<0 ∧ -minus/plus∈Icc l h) := by
  by_cases flat : ∃ θ : ℝ, EqOn ψ (fun _ => θ) {y | 0<y 0}
  · obtain ⟨θ,same⟩ := flat
    let x : P := ![1,0]
    have hx : 0<x 0 := one_pos
    have localPhase : ψ =ᶠ[𝓝 x] fun _ => θ :=
      ((continuous_apply (0:Fin 2)).continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => same hy
    obtain ⟨_,_,_,_,_,_,_,_,forward⟩ := based_rotation_forward_data s hr mark hw hv pos rr rz rp agree
    have f := forward x hx
    have g := inverse_rotation_equation s.inc hr mark hw rr rz rp agree x hx
    rw [weighted_source_of_flat_phase localPhase] at f g
    simp only [x,Matrix.cons_val_zero,mul_one] at f g
    have minus : forceSlope (inverseCoord s.chart) (axisRotation v) s.point=0 := by
      change 0= -forceSlope (inverseCoord s.chart) (axisRotation v) s.point at g
      linarith
    exact Or.inl ⟨f.symm,minus,zero_forward_slope_diagonal s hr mark hw hv pos rr rz rp agree f.symm⟩
  · exact Or.inr ⟨flat,physical_rotation_slope_interval s hl stretch hr mark hw hv pos rr rz rp agree flat⟩

end
end Ericksen.Plane.Meridian
