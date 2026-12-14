import Ericksen.RotationSpectrumContinuation
import Ericksen.GlobalSlopeBounds

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame RadialLift Cartesian Matrix
noncomputable section

/-- Rotate a quotient test vector by a right angle. Testing the full
gradient on a horizontal lift gives the upper bound; cancelling its angular
output gives the lower bound for the very same meridional length. -/
theorem adjugate_form_bounds (a b c d p t m k l h : ℝ) (hk : k≠0) (hl : 0≤l)
    (bound : ∀ x : V, let L : Mat := !![a,0,b;m*p,k,m*t;c,0,d]
      l*dot x x≤dot (L.mulVec x) (L.mulVec x) ∧ dot (L.mulVec x) (L.mulVec x)≤h*dot x x)
    (u z : ℝ) :
    l*(u^2+z^2) ≤ (a*z-b*u)^2+(c*z-d*u)^2 ∧
    (a*z-b*u)^2+(c*z-d*u)^2 ≤ h*(u^2+z^2) := by
  let n := -(m*(p*z-t*u))/k
  have cancel : k*n= -(m*(p*z-t*u)) := by dsimp [n]; field_simp; ring
  have bot := (bound ![z,n,-u]).1
  have top := (bound ![z,0,-u]).2
  simp [dot,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] at bot top
  have cross : m*p*z+k*n+ -(m*t*u)=0 := by linear_combination cancel
  rw [cross] at bot
  constructor
  · linarith only [bot,mul_nonneg hl (sq_nonneg n)]
  · linarith only [top,sq_nonneg (m*p*z-m*t*u)]

/-- Sharp spectral comparison of the physical normalized mobilities on the
entire open quotient, obtained by continuing polynomial identities. -/
theorem rotation_mobility_bounds {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v l h : ℝ}
    (hl : 0<l) (stretch : ∀ i,d i∈Icc l h) (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v) :
    let A := scalarQuotientMobility (fun y : P => v^2*(R y)^2/(y 0)^2)
    ∀ y : P,0<y 0 → ∀ x : P,l*quotientForm A y x ≤ quotientForm (inverseRotationMobility R Z v) y x ∧
      quotientForm (inverseRotationMobility R Z v) y x ≤ h*quotientForm A y x := by
  dsimp only
  have pencil := global_rotation_pencil s hr mark rr rz rp agree
  have positive := (based_rotation_forward_data s hr mark hw hv pos rr rz rp agree).1
  intro y hy x
  let a := v^2*(R y)^2/(y 0)^2
  have ha : 0≤a := by dsimp [a]; positivity
  have hk : R y*(v/w)/y 0≠0 := div_ne_zero (mul_ne_zero (positive y hy).ne' (div_ne_zero hv hw)) hy.ne'
  have full := square_bounds_of_pencil (unitMeridianGradient R Z ψ (v/w) v y) d
    (fun i => hl.trans_le (stretch i).1) stretch (pencil y hy)
  have form := adjugate_form_bounds _ _ _ _ _ _ _ _ _ _ hk hl.le full (x 0) (x 1)
  have bot := mul_le_mul_of_nonneg_left form.1 ha
  have top := mul_le_mul_of_nonneg_left form.2 ha
  simp [quotientForm,scalarQuotientMobility,inverseRotationMobility,meridianGram,adjugate_fin_two,Fin.sum_univ_two]
  dsimp only [a] at bot top
  constructor <;> linarith only [bot,top]

/-- Entry bounds following from two quadratic-form bounds in dimension two.
The off-diagonal entry is tested with both signs. -/
theorem entries_of_two_form_bounds {B : P → Fin 2 → Fin 2 → ℝ} {y : P} {H : ℝ}
    (sym : B y 0 1=B y 1 0)
    (form : ∀ x : P, 0≤quotientForm B y x ∧ quotientForm B y x≤H*(∑ i,x i^2)) (i j : Fin 2) :
    B y i j=B y j i ∧ |B y i j|≤H := by
  have d0 := form ![1,0]; have d1 := form ![0,1]
  have plus := (form ![1,1]).2; have minus := (form ![1,-1]).2
  simp [quotientForm,Fin.sum_univ_two,←sym] at d0 d1 plus minus
  have off : |B y 0 1|≤H := abs_le.mpr ⟨by linarith,by linarith⟩
  fin_cases i <;> fin_cases j
  · exact ⟨rfl,(abs_of_nonneg d0.1).symm ▸ d0.2⟩
  · exact ⟨sym,off⟩
  · exact ⟨sym.symm,sym ▸ off⟩
  · exact ⟨rfl,(abs_of_nonneg d1.1).symm ▸ d1.2⟩

/-- For the same physical marked chart, a nonconstant phase forces two
nonzero pressure slopes of opposite signs. Their signed ratio lies in the
closed spectral interval, and both endpoints are retained. -/
theorem physical_rotation_slope_interval {d : Vec 3} (s : BasedFrame d) {q : V} {R Z ψ : P → ℝ} {w v l h : ℝ}
    (hl : 0<l) (stretch : ∀ i,d i∈Icc l h) (hr : 0<q 0) (mark : F3.source q=s.chart.base.coords)
    (hw : w≠0) (hv : v≠0) (pos : 0<R (radiusHeight q))
    (rr : AnalyticOnNhd ℝ R {y | 0<y 0}) (rz : AnalyticOnNhd ℝ Z {y | 0<y 0})
    (rp : AnalyticOnNhd ℝ ψ {y | 0<y 0})
    (agree : placed s.chart ∘ F3.source =ᶠ[𝓝 q] quotientPlacement R Z ψ (v/w) v)
    (nonconstant : ¬∃ b : ℝ, EqOn ψ (fun _ => b) {y | 0<y 0}) :
    let plus := forceSlope (placed s.chart) (axisRotation w) s.chart.base.coords
    let minus := forceSlope (inverseCoord s.chart) (axisRotation v) s.point
    plus≠0 ∧ minus≠0 ∧ plus*minus<0 ∧ -minus/plus∈Icc l h := by
  let a := fun y : P => v^2*(R y)^2/(y 0)^2
  let A := scalarQuotientMobility a
  let B := inverseRotationMobility R Z v
  obtain ⟨_,lo,H,C,hlo,hC,range,grad,forward⟩ := based_rotation_forward_data s hr mark hw hv pos rr rz rp agree
  have hH := hlo.le.trans ((range ![1,0] one_pos).1.trans (range ![1,0] one_pos).2)
  have hh := hl.le.trans ((stretch 0).1.trans (stretch 0).2)
  have shape (y x : P) : quotientForm A y x=a y*(∑ i,x i^2) := by
    simp [quotientForm,A,scalarQuotientMobility,Fin.sum_univ_two]; ring
  have sharp := rotation_mobility_bounds s hl stretch hr mark hw hv pos rr rz rp agree
  have ra (i j : Fin 2) : ContDiffOn ℝ 1 (fun y => A y i j) {y | 0<y 0} := by
    intro y hy
    by_cases eq : i=j
    · simp only [A,scalarQuotientMobility,eq,if_true]
      exact (((analyticAt_const.mul ((rr y hy).pow 2)).div
        (((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).analyticAt y).pow 2) (pow_ne_zero 2 (ne_of_gt hy))) :
        AnalyticAt ℝ a y).contDiffAt.contDiffWithinAt
    · simp only [A,scalarQuotientMobility,eq,if_false]; exact contDiffWithinAt_const
  have rb (i j : Fin 2) : ContDiffOn ℝ 1 (fun y => B y i j) {y | 0<y 0} :=
    fun y hy => (inverse_mobility_analytic v hy (rr y hy) (rz y hy) i j).contDiffAt.contDiffWithinAt
  have sa (y : P) (hy : 0<y 0) (i j : Fin 2) : A y i j=A y j i ∧ |A y i j|≤H := by
    have low : 0≤a y := hlo.le.trans (range y hy).1
    have high : a y≤H := (range y hy).2
    by_cases e : i=j <;> simp [A,scalarQuotientMobility,e,Ne.symm,eq_comm,abs_of_nonneg low,high,hH]
  have sb (y : P) (hy : 0<y 0) (i j : Fin 2) : B y i j=B y j i ∧ |B y i j|≤h*H := by
    apply entries_of_two_form_bounds _ _ i j
    · simp [B,inverseRotationMobility,adjugate_fin_two,meridianGram,mul_comm]
    intro x
    have both := sharp y hy x
    rw [shape] at both
    have sq : 0≤∑ i,x i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    exact ⟨(mul_nonneg hl.le (mul_nonneg (hlo.le.trans (range y hy).1) sq)).trans both.1,
      both.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (range y hy).2 sq) hh)⟩
  apply nonconstant_phase_slope_interval hH (mul_nonneg hh hH) hC hlo hl ra rb sa sb
    (fun y hy => (rp y hy).contDiffAt.contDiffWithinAt) grad _ sharp forward
    (inverse_rotation_equation s.inc hr mark hw rr rz rp agree) nonconstant
  intro y hy x
  rw [shape]
  exact mul_le_mul_of_nonneg_right (range y hy).1 (Finset.sum_nonneg fun i _ => sq_nonneg _)

end
end Ericksen.Plane.Meridian
