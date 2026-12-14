import Ericksen.MovingCurveJets

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- A circle of physical radius R in a fixed-azimuth meridian, with angular
phase at the mark and arclength parameter for orthonormal radial/axial axes. -/
def meridianCircle (o u v : V) (R θ t : ℝ) : V :=
  o + (R*Real.cos (θ+t/R)) • u + (R*Real.sin (θ+t/R)) • v

/-- The based Cartesian blow-up of a curve, with physical arclength scaled
by the same positive length as the coordinates. -/
def curveZoom (x : ℝ → V) (δ t : ℝ) : V := δ⁻¹ • (x (δ*t)-x 0)

/-- The based zoom of an arclength circle retains its first derivative and
multiplies its physical normal acceleration by the inverse bracket scale. -/
theorem zoomed_circle_jets (o u v : V) (R θ δ : ℝ) (r : 0<R) (d : δ≠0) :
    let x:=curveZoom (meridianCircle o u v R θ) δ
    x 0=0 ∧ ContDiff ℝ 2 x ∧ deriv x 0=(-Real.sin θ) • u + Real.cos θ • v ∧
      deriv (deriv x) 0=(-δ/R) • (Real.cos θ • u + Real.sin θ • v) := by
  let ang (t : ℝ):=θ+δ*t/R
  have da (t) : HasDerivAt ang (δ/R) t:=by
    simpa [ang] using ((((hasDerivAt_id t).const_mul δ).div_const R).const_add θ)
  let x:=curveZoom (meridianCircle o u v R θ) δ
  have dx (t) : HasDerivAt x ((-Real.sin (ang t)) • u + Real.cos (ang t) • v) t := by
    have h:=((((((da t).cos.const_mul R).smul_const u).const_add o).add
      (((da t).sin.const_mul R).smul_const v)).sub_const (meridianCircle o u v R θ 0)).const_smul δ⁻¹
    convert h using 1
    simp only [smul_add,smul_smul]
    congr 1 <;> congr 1 <;> field_simp
    ring
  have dd:=(funext fun t => (dx t).deriv)
  have dda:=(((da 0).sin.neg.smul_const u).add ((da 0).cos.smul_const v)).deriv
  have zero : ang 0=θ:=by simp [ang]
  dsimp only
  refine ⟨by simp [curveZoom],?_,by simpa only [zero] using (dx 0).deriv,?_⟩
  · have sm : ContDiff ℝ 2 ang:=contDiff_const.add ((contDiff_const.mul contDiff_id).div_const R)
    exact contDiff_const.smul (((contDiff_const.add ((contDiff_const.mul sm.cos).smul contDiff_const)).add
      ((contDiff_const.mul sm.sin).smul contDiff_const)).sub contDiff_const)
  · change deriv (deriv x) 0=_
    rw [dd,dda,zero,smul_add,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- Squared length of the meridian velocity after orthogonal projection
off the actual angular or screw velocity (0,ωr,p) in its adapted frame. -/
theorem meridian_projected_speed (ω r p x y : ℝ) (spin : ω≠0) (rad : 0<r) :
    let Y : V:=![0,ω*r,p]
    let v : V:=![x,0,y]
    let h:=v-(dot Y v/dot Y Y) • Y
    dot h h=x^2+((ω*r)^2/((ω*r)^2+p^2))*y^2 := by
  have nz : (ω*r)^2+p^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero spin rad.ne')) (sq_nonneg p)).ne'
  dsimp only; simp [dot,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,←sq]
  field_simp; ring

/-- One strictly positive lower bound for the squared projected speed on a
fixed radial band, uniformly in the arclength tangent and axial pitch held fixed. -/
theorem meridian_band_floor (ω p a b : ℝ) (spin : ω≠0) (pa : 0<a) (ab : a≤b) :
    ∃ c : ℝ,0<c ∧ ∀ r∈Icc a b,∀ x y : ℝ,x^2+y^2=1 →
      c≤x^2+((ω*r)^2/((ω*r)^2+p^2))*y^2 := by
  let c:=(ω*a)^2/((ω*b)^2+p^2)
  have num:=sq_pos_of_ne_zero (mul_ne_zero spin pa.ne')
  have den:=add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero spin (pa.trans_le ab).ne')) (sq_nonneg p)
  have order {s t : ℝ} (ps : 0≤s) (st : s≤t) : (ω*s)^2≤(ω*t)^2:=by
    rw [mul_pow,mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ps st 2) (sq_nonneg ω)
  have one : c≤1:=(div_le_one den).mpr ((order pa.le ab).trans (le_add_of_nonneg_right (sq_nonneg p)))
  refine ⟨c,div_pos num den,?_⟩
  intro r hr x y unit
  have bot:=add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero spin (pa.trans_le hr.1).ne')) (sq_nonneg p)
  have bound : c≤(ω*r)^2/((ω*r)^2+p^2) := by
    exact div_le_div₀ (sq_nonneg _) (order pa.le hr.1) bot (add_le_add_right (order (pa.le.trans hr.1) hr.2) _)
  calc
    c=c*(x^2+y^2):=by rw [unit,mul_one]
    _≤_:=by rw [mul_add]; exact add_le_add (mul_le_of_le_one_left (sq_nonneg x) one) (mul_le_mul_of_nonneg_right bound (sq_nonneg y))

/-- The acceleration of zoomed fixed-radius circles tends to zero even when
their marks, meridian frames and angles vary. Only a uniform upper bound
on the two frame-vector norms is used. -/
theorem zoomed_circle_acceleration (o u v : ℕ → V) (θ δ : ℕ → ℝ) (R B : ℝ)
    (rad : 0<R) (nonzero : ∀ n,δ n≠0) (small : Tendsto δ atTop (𝓝 0))
    (bound : ∀ n,‖u n‖+‖v n‖≤B) :
    Tendsto (fun n => deriv (deriv (curveZoom (meridianCircle (o n) (u n) (v n) R (θ n)) (δ n))) 0)
      atTop (𝓝 0) := by
  have upper (n) : ‖Real.cos (θ n) • u n + Real.sin (θ n) • v n‖≤B := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))).trans (bound n)
  have decay : Tendsto (fun n => |-(δ n)/R| * B) atTop (𝓝 0):=by
    simpa using ((small.neg.div_const R).abs.mul_const B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ decay
  intro n
  rw [(zoomed_circle_jets (o n) (u n) (v n) R (θ n) (δ n) rad (nonzero n)).2.2.2,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (upper n) (abs_nonneg _)

end
end Ericksen.Plane
