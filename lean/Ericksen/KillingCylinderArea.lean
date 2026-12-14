import Ericksen.DevelopedKillingGram
import Ericksen.ScrewSectionMeasurements
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory Matrix Ericksen.Local
noncomputable section

/-- The pure-rotation normalized metric on the half-plane. The tangent
components are radial, angular, and axial, in the physical orthonormal frame. -/
theorem rotation_normalized_metric {ω r : ℝ} (ho : ω≠0) (hr : 0<r) (dr dθ dz : ℝ) :
    let Y:V:=![0,ω*r,0]
    let v:V:=![dr,r*dθ,dz]
    normalizedKillingMetric Y v v=(dr^2+dz^2)/(ω^2*r^2) := by
  dsimp only
  rw [(normalized_killing_projection _ _ _ (by simp [dot,Fin.sum_univ_three,ho,hr.ne'])).2]
  simp [dot,Fin.sum_univ_three]
  field_simp;ring

/-- For a screw of nonzero pitch the invariant label is θ−ωz/τ.
This equality tests any lift of a tangent vector at positive radius. -/
theorem screw_normalized_metric {ω τ r : ℝ} (ht : τ≠0) (dr dθ dz : ℝ) :
    let Y:V:=![0,ω*r,τ]
    let v:V:=![dr,r*dθ,dz]
    normalizedKillingMetric Y v v=dr^2/(ω^2*r^2+τ^2)+
      (τ^2*r^2)/(ω^2*r^2+τ^2)^2*(dθ-ω*dz/τ)^2 := by
  have pos : 0<ω^2*r^2+τ^2:=add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero ht)
  have den : dot (![0,ω*r,τ]:V) ![0,ω*r,τ]=ω^2*r^2+τ^2:=by simp [dot,Fin.sum_univ_three];ring
  dsimp only
  rw [(normalized_killing_projection _ _ _ (den.trans_ne pos.ne')).2,den]
  simp [dot,Fin.sum_univ_three];field_simp [pos.ne',ht];ring

/-- The radial density including one full angular turn of the screw quotient. -/
def screwRingArea (ω τ r : ℝ) := 2*Real.pi*|τ| *r/((ω^2*r^2+τ^2)*screwLength ω τ r)

/-- The area density is the square root of the metric determinant times 2π.
The identity extends continuously to radial label zero. -/
theorem screw_ring_area_from_metric {ω τ r : ℝ} (ht : τ≠0) (hr : 0≤r) :
    screwRingArea ω τ r=2*Real.pi*Real.sqrt ((1/(ω^2*r^2+τ^2))*((τ^2*r^2)/(ω^2*r^2+τ^2)^2)) := by
  let B:=ω^2*r^2+τ^2
  have hb : 0<B:=add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero ht)
  have hs:=Real.sq_sqrt hb.le
  have hp:=Real.sqrt_pos.mpr hb
  have h : Real.sqrt ((1/B)*((τ^2*r^2)/B^2))=|τ| *r/(B*Real.sqrt B) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    field_simp [hb.ne',hp.ne']
    linear_combination (τ^2*r^2*B^2)*hs - (r^2*B^3)*(sq_abs τ)
  change 2*Real.pi*|τ| *r/(B*Real.sqrt B)=2*Real.pi*Real.sqrt ((1/B)*_)
  rw [h];ring

/-- Exact improper polar area, including integrability of the nonnegative
density. Both signs of pitch and spin give the same mass 2π/ω². -/
theorem screw_normalized_total_area {ω τ : ℝ} (ho : ω≠0) (ht : τ≠0) :
    IntegrableOn (screwRingArea ω τ) (Ioi 0) ∧
    ∫ r in Ioi (0:ℝ),screwRingArea ω τ r=2*Real.pi/ω^2 := by
  let K:=2*Real.pi*|τ|/ω^2
  let F:=fun r : ℝ=> -K/screwLength ω τ r
  have hp (r : ℝ) : 0<ω^2*r^2+τ^2:=add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero ht)
  have hs (r : ℝ) : 0<screwLength ω τ r:=Real.sqrt_pos.mpr (hp r)
  have deriv (r : ℝ) : HasDerivAt F (screwRingArea ω τ r) r := by
    have d:=(((hasDerivAt_pow 2 r).const_mul (ω^2)).add_const (τ^2)).sqrt (hp r).ne'
    have len : HasDerivAt (screwLength ω τ) _ r:=d
    have diff:=(hasDerivAt_const r (-K)).div len (hs r).ne'
    convert diff using 1
    have sq : (screwLength ω τ r)^2=ω^2*r^2+τ^2:=Real.sq_sqrt (hp r).le
    change screwRingArea ω τ r=(0*screwLength ω τ r- -K*_)/(screwLength ω τ r)^2
    unfold screwRingArea;simp only [zero_mul,neg_mul,zero_sub,neg_neg];dsimp [K]
    change _=(_ * ((ω^2*(2*r^1))/(2*screwLength ω τ r)))/(screwLength ω τ r)^2
    rw [sq];field_simp [ho,(hp r).ne',(hs r).ne'];ring
  have grow : Tendsto (screwLength ω τ) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_id (α:=ℝ)).const_mul_atTop (abs_pos.mpr ho))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    change |ω| *r≤Real.sqrt _
    apply (Real.le_sqrt (by positivity) (hp r).le).2
    rw [mul_pow,sq_abs];linarith [sq_nonneg τ]
  have lim : Tendsto F atTop (𝓝 0):=by
    simpa only [mul_zero,div_eq_mul_inv] using (tendsto_const_nhds (x:= -K)).mul (tendsto_inv_atTop_zero.comp grow)
  have nn (r : ℝ) (hr : r∈Ioi (0:ℝ)) : 0≤screwRingArea ω τ r:=by
    exact div_nonneg (mul_nonneg (by positivity) hr.le) (mul_nonneg (hp r).le (hs r).le)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _=>deriv x) nn lim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _=>deriv x) nn lim]
  simp [F,K,screwLength,Real.sqrt_sq_eq_abs];field_simp [ho,abs_ne_zero.mpr ht];ring
end
end Ericksen.OneTwist
