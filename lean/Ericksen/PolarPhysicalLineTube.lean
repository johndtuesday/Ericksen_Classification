import Ericksen.PolarRadialVelocity
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Projection of the normalized tangent onto the radial unit vector is one. -/
theorem pole_radial_tangent_reading (θ : ℝ) (D : V) (h : dot (tubeRadialUnit θ) D≠0) :
    dot (tubeRadialUnit θ) (poleRadialTangent θ D)=1 := by
  have scale (a : ℝ) : dot (tubeRadialUnit θ) (a • D)=a*dot (tubeRadialUnit θ) D := by
    simp [dot,Finset.mul_sum,Pi.smul_apply,mul_left_comm]
  rw [poleRadialTangent,scale,inv_mul_cancel₀ h]

/-- The Cartesian image of a lifted ODE trajectory has exactly the
actual director divided by its signed radial component as velocity. -/
theorem pole_cartesian_principal_path {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3)
    {f : ℝ → V} {t : ℝ} (ode : HasDerivAt f (poleRadiusVelocity g j (f t)) t)
    (radius : f t 0≠0) (rad : dot (tubeRadialUnit (f t 1)) (poleRadiusDirector g j (f t))≠0) :
    HasDerivAt (fun s=>cyl (f s 0) (f s 1) (f s 2)) (poleRadialTangent (f t 1) (poleRadiusDirector g j (f t))) t := by
  let v:=poleRadialTangent (f t 1) (poleRadiusDirector g j (f t))
  let θ:=f t 1
  let T:=dot (tubeAngularUnit θ) v
  have rd : HasDerivAt (fun s=>f s 0) 1 t:=hasDerivAt_pi.mp ode 0
  have ad : HasDerivAt (fun s=>f s 1) (T/f t 0) t:=hasDerivAt_pi.mp ode 1
  have zd : HasDerivAt (fun s=>f s 2) (v 2) t:=hasDerivAt_pi.mp ode 2
  have rr : Real.cos θ*v 0+Real.sin θ*v 1=1 := by
    simpa [dot,tubeRadialUnit,cyl,Fin.sum_univ_three,v,θ] using pole_radial_tangent_reading _ _ rad
  have atang : T= -Real.sin θ*v 0+Real.cos θ*v 1 := by simp [T,dot,tubeAngularUnit,Fin.sum_univ_three]
  have xdir : Real.cos θ-Real.sin θ*T=v 0 := by
    rw [atang];linear_combination -Real.cos θ*rr+v 0*(Real.sin_sq_add_cos_sq θ)
  have ydir : Real.sin θ+Real.cos θ*T=v 1 := by
    rw [atang];linear_combination -Real.sin θ*rr+v 1*(Real.sin_sq_add_cos_sq θ)
  apply hasDerivAt_pi.mpr;intro k;fin_cases k
  · apply (rd.mul ((Real.hasDerivAt_cos θ).comp t ad)).congr_deriv
    change 1*Real.cos θ+f t 0*(-Real.sin θ*(T/f t 0))=v 0
    rw [←xdir];field_simp;ring
  · apply (rd.mul ((Real.hasDerivAt_sin θ).comp t ad)).congr_deriv
    change 1*Real.sin θ+f t 0*(Real.cos θ*(T/f t 0))=v 1
    rw [←ydir];field_simp
  · exact zd

/-- Quantitative tube data in physical radius on the signed unit-height slab.
The slope and divergence constants work on every unwrapped angular sheet. -/
def PolePrincipalTube {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (j : Fin 3) (R K C : ℝ) : Prop :=
  ∀ x : V,0<x 0 → x 0<R → |x 2-Real.cos e|≤1/2 →
    let D:=poleRadiusDirector g j x
    let f:=g.frame (poleRadiusLabel x)
    let r:=dot (tubeRadialUnit (x 1)) D
    1/3≤|r| ∧ ContDiffAt ℝ 1 (poleRadiusVelocity g j) x ∧
      |poleRadiusVelocity g j x 1|≤6/(x 0) ∧ |poleRadiusVelocity g j x 2|≤K*(x 0) ∧
      |vectorDiv (poleDirector f j) f.chart.base.coords-r/(x 0)|≤C

/-- The physical radial label gives a C¹ principal-line tube with angular
speed at most 6/r, height speed at most Kr, and bounded divergence remainder. -/
theorem pole_physical_principal_tube {d c q U w S e i s δ B j} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (iso : PoleIsolatedLabel g e i s δ B) (hj : j≠i) (line : PoleRadialLine g e j) (div : PoleSlabDivergence g e i) :
    ∃ R K C : ℝ,0<R ∧ 0≤K ∧ 0≤C ∧ PolePrincipalTube g e j R K C := by
  obtain ⟨a,line⟩:=line
  obtain ⟨b,C,pc,div⟩:=div (1/2) 2 (by norm_num) (by norm_num)
  obtain ⟨T,pt,tilt⟩:=pole_relative_axial_tilt g pos inj H iso
  let W:=min s (Real.exp (min a b))
  have pw : 0<W:=lt_min iso.width (Real.exp_pos _)
  refine ⟨W/2,6*T,C,by positivity,by positivity,pc,?_⟩
  intro x px small slab
  have ht : 0<Real.cos e*x 2 ∧ 1/2≤|x 2| ∧ |x 2|≤2 := by
    rcases pole with h|h <;> rw [h] at slab ⊢
    · rw [Real.cos_zero] at slab ⊢
      have hz : 0<x 2:=by linarith [(abs_le.mp slab).1]
      rw [one_mul,abs_of_pos hz];exact ⟨hz,by linarith [(abs_le.mp slab).1],by linarith [(abs_le.mp slab).2]⟩
    · rw [Real.cos_pi] at slab ⊢
      have hz : x 2<0:=by linarith [(abs_le.mp slab).2]
      rw [neg_one_mul,abs_of_neg hz];exact ⟨by linarith,by linarith [(abs_le.mp slab).2],by linarith [(abs_le.mp slab).1]⟩
  let p : P:=![Real.log (x 0),x 1]
  let y:=poleRadiusLabel x
  let D:=poleRadiusDirector g j x
  have hh : 0 < |x 2|:=by linarith [ht.2.1]
  have prod : x 0/|x 2|<W := (div_lt_iff₀ hh).mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.2.1 pw.le])
  have left : p 0-Real.log |x 2|<min a b := by
    change Real.log _ - _ < _
    rw [←Real.log_div px.ne' hh.ne',Real.log_lt_iff_lt_exp (div_pos px hh)]
    exact prod.trans_le (min_le_right ..)
  have mark : (g.frame y).chart.base.coords=tubeLogPosition y:=g.mark y
  have rad:=line (x 2) ht.1 p (left.trans_le (min_le_left ..))
  change 1/3≤|dot (tubeRadialUnit (x 1)) (poleDirector (g.frame y) j (g.frame y).chart.base.coords)| at rad
  rw [mark] at rad
  let r:=dot (tubeRadialUnit (x 1)) D
  change 1/3≤|r| at rad
  have nr : r≠0:=abs_pos.mp (lt_of_lt_of_le (by norm_num) rad)
  have ir : |r⁻¹|≤3 := by rw [abs_inv,inv_le_comm₀ (abs_pos.mpr nr) (by norm_num)];norm_num at *;assumption
  let Z:=dot (tubeAngularUnit (x 1)) D
  have ax:=tilt (x 2) ht.1 p (by simpa [p,Real.exp_log px] using prod.le.trans (min_le_left ..)) j hj
  change |poleDirector (g.frame y) j (g.frame y).chart.base.coords 2| ≤ T*(Real.exp (Real.log (x 0))/|x 2|) at ax
  rw [mark,Real.exp_log px] at ax
  have length:=(pole_director_germ pos inj (g.frame y)).self_of_nhds.1
  rw [mark] at length
  have unit (k : Fin 3) : |D k|≤1:=pole_ruler_entry_le_one length j k
  have angle : |Z|≤2 := by
    have z : Z= -Real.sin (x 1)*D 0+Real.cos (x 1)*D 1 := by simp [Z,dot,tubeAngularUnit,Fin.sum_univ_three]
    rw [z]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_neg]
    nlinarith [mul_le_mul (Real.abs_sin_le_one (x 1)) (unit 0) (abs_nonneg _) zero_le_one,
      mul_le_mul (Real.abs_cos_le_one (x 1)) (unit 1) (abs_nonneg _) zero_le_one]
  have angular : dot (tubeAngularUnit (x 1)) (poleRadialTangent (x 1) D)=r⁻¹*Z := by
    simp [poleRadialTangent,Z,r,dot,Finset.mul_sum,Pi.smul_apply,mul_left_comm]
  have rem:= div (x 2) ht.1 ⟨ht.2.1,ht.2.2⟩ p (left.trans_le (min_le_right ..)) j hj
  change |vectorDiv (poleDirector (g.frame y) j) (g.frame y).chart.base.coords-dot (tubeRadialUnit (x 1)) (poleDirector (g.frame y) j (g.frame y).chart.base.coords)/Real.exp (Real.log (x 0))|≤C at rem
  rw [mark,Real.exp_log px] at rem
  refine ⟨rad,pole_radius_velocity_regular g pos inj j x px nr,?_,?_,by simpa only [poleRadiusDirector, g.mark,y] using rem⟩
  · change |dot _ (poleRadialTangent (x 1) D)/(x 0)|≤_
    rw [angular,abs_div,abs_of_pos px,abs_mul]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul ir angle (abs_nonneg _) (by norm_num : (0:ℝ)≤3)]) px.le
  · change |r⁻¹*D 2|≤_
    rw [abs_mul]
    have h : x 0/|x 2|≤2*(x 0) := (div_le_iff₀ hh).mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.2.1 px.le])
    change |D 2|≤_ at ax
    nlinarith only [mul_le_mul ir (ax.trans (mul_le_mul_of_nonneg_left h pt)) (abs_nonneg (D 2)) (by norm_num : (0:ℝ)≤3)]
end
end Ericksen.Plane.Dilation
