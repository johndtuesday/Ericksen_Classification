import Ericksen.PhysicalNullTransport
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The diagonal coefficient of the material leaf metric in a principal coordinate. -/
def poleLeafWeight (L : Fin 3 → V → ℝ) (t : V) (i : Fin 3) (y : V) :=
  (netLapse L i y)^2/t i

/-- The two horizontal coordinate covectors of the forward chart are analytic
and read the time, lapse, and height velocities on each displacement. -/
theorem moving_chart_readings {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (h : isMovingMiddlePoleChart L t p Z K) :
    let l := netLapse L 1
    AnalyticAt ℝ l p ∧ AnalyticAt ℝ Z p ∧
      ∀ᶠ y in 𝓝 p,∀ v : V,fderiv ℝ (K : V → V) y v= ![v 1,fderiv ℝ l y v,fderiv ℝ Z y v] := by
  intro l
  have coord (i : Fin 3) := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt (K p)).comp h.2.2.1
  have al : AnalyticAt ℝ l p := by have e:=coord 1;rw [h.1] at e;exact e
  have az : AnalyticAt ℝ Z p := by have e:=coord 2;rw [h.1] at e;exact e
  refine ⟨al,az,?_⟩
  filter_upwards [al.eventually_analyticAt,az.eventually_analyticAt] with y a b
  rw [h.1];exact (moving_null_chart_jacobian a b).2.2

/-- Polarization identifies the mixed material measurement with its flat
Lorentz measurement for any two tangents on the same leaf. -/
theorem moving_chart_polarization {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (h : isMovingMiddlePoleChart L t p Z K) :
    ∀ᶠ y in 𝓝 p,∀ u v : V,u 1=0 → v 1=0 →
      let J := fderiv ℝ (K : V → V) y
      poleLeafWeight L t 0 y*u 0*v 0+poleLeafWeight L t 2 y*u 2*v 2=
        J u 1*J v 2+J u 2*J v 1 := by
  filter_upwards [h.2.2.2.2.2] with y eq
  intro u v hu hv J
  have sum := eq (u+v) (by simp [hu,hv])
  simp only [map_add,Pi.add_apply] at sum
  dsimp only [J,poleLeafWeight]
  linear_combination (sum-eq u hu-eq v hv)/2

/-- The diagonal coefficients and zero mixed term in the two actual forward
coordinate columns. Their determinant is nonzero on the entire germ. -/
theorem null_forward_metric_columns {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (h : isMovingMiddlePoleChart L t p Z K) :
    let l := netLapse L 1
    ∀ᶠ y in 𝓝 p,2*(pd 0 l y*pd 0 Z y)=poleLeafWeight L t 0 y ∧
      2*(pd 2 l y*pd 2 Z y)=poleLeafWeight L t 2 y ∧
      pd 0 l y*pd 2 Z y+pd 0 Z y*pd 2 l y=0 ∧ nullSpatialJac l Z y≠0 := by
  intro l
  obtain ⟨c,_,area⟩ := h.2.2.2.2.1
  filter_upwards [moving_chart_polarization h,(moving_chart_readings h).2.2,area] with y form read det
  have pv (i j : Fin 3) (hi : i≠1) (hj : j≠1) := form (basisVector i) (basisVector j)
    (by simp [basisVector,hi,Ne.symm hi]) (by simp [basisVector,hj,Ne.symm hj])
  have a:=pv 0 0 (by decide) (by decide)
  have b:=pv 2 2 (by decide) (by decide)
  have m:=pv 0 2 (by decide) (by decide)
  simp only [read] at a b m
  change _=pd 0 l y*pd 0 Z y+pd 0 Z y*pd 0 l y at a
  change _=pd 2 l y*pd 2 Z y+pd 2 Z y*pd 2 l y at b
  change _=pd 0 l y*pd 2 Z y+pd 0 Z y*pd 2 l y at m
  simp [basisVector] at a b m
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro e
  rw [e,mul_zero] at det
  exact (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) det.symm

/-- Differentiation of a diagonal metric weight in either horizontal direction
gives twice its logarithmic length derivative times that weight. -/
theorem null_weight_derivative {L : Fin 3 → V → ℝ} {p t : V} (i j : Fin 3)
    (a : AnalyticAt ℝ (L i) p) :
    pd j (poleLeafWeight L t i) p=2*pd j (L i) p*poleLeafWeight L t i p := by
  let H := netLapse L i
  have h : AnalyticAt ℝ H p := a.rexp'
  have hh : DifferentiableAt ℝ (fun y=>H y*H y) p := h.differentiableAt.mul h.differentiableAt
  have d : pd j H p=H p*pd j (L i) p := by unfold pd H netLapse;rw [a.differentiableAt.hasFDerivAt.exp.fderiv];rfl
  unfold poleLeafWeight;simp only [pow_two,div_eq_mul_inv]
  rw [(null_partial_rules hh (g:=fun _=>(t i)⁻¹) (differentiableAt_const _) j).2.2,
    (null_partial_rules h.differentiableAt h.differentiableAt j).2.2,d]
  have zero : pd j (fun _ : V=>(t i)⁻¹) p=0 := by simp [pd]
  rw [zero];dsimp only [H];ring

end
end Ericksen.OneTwist
