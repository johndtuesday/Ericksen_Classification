import Ericksen.PolarPhysicalAngleRate
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- When the horizontal dyads add to the identity, the two transverse unit
angles have sum at most twice the aligned director's squared horizontal length.
The algebra allows a zero horizontal projection. -/
theorem pole_complementary_angle_algebra {x y z : ℝ} {U V W : ℂ} (px : 0≤x) (hy : y≤1) (hz : z≤1)
    (total : x+y+z=2) (dyad : (x:ℂ)*U+(y:ℂ)*V+(z:ℂ)*W=0) (u : ‖U‖≤1) (v : ‖V‖≤1) (w : ‖W‖≤1) :
    ‖V+W‖≤2*x := by
  have id : V+W=((1-y:ℝ):ℂ)*V+((1-z:ℝ):ℂ)*W-(x:ℂ)*U := by push_cast;linear_combination dyad
  rw [id]
  apply (norm_sub_le ..).trans
  apply (add_le_add_right (norm_add_le ..) _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg px,
    abs_of_nonneg (sub_nonneg.mpr hy),abs_of_nonneg (sub_nonneg.mpr hz)]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hy) v,mul_le_of_le_one_right (sub_nonneg.mpr hz) w,
    mul_le_of_le_one_right px u]

/-- At any physical mark the sum of the two transverse cylindrical angle
readings is controlled by the squared horizontal projection of the third line. -/
theorem pole_fixed_complementary_angles {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (h : ℝ) (p : P) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let f:=g.frame ![p 0,p 1,h]
    ‖poleFixedAngle g h j p+poleFixedAngle g h k p‖≤2*horizontalLengthSq (poleDirector f i f.chart.base.coords) := by
  intro f
  let A t:=poleDirector f t f.chart.base.coords
  let H t:=horizontalLengthSq (A t)
  let m t:=poleHorizontalNumber (A t)^2
  let rot:=Complex.exp (-2*Complex.I*(p 1:ℂ))
  let u t:=poleFixedAngle g h t p
  have reading (t) : u t=rot*(m t/(H t:ℂ)) := rfl
  have number (t) : ‖m t‖=H t:=pole_horizontal_square_norm _
  have positive (t) : 0≤H t := (number t) ▸ norm_nonneg _
  have angle (t) : ‖u t‖≤1 := by
    rw [reading,norm_mul,norm_div,number,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive t)]
    have rnorm : ‖rot‖=1 := by simp [rot,Complex.norm_exp,Complex.mul_re]
    rw [rnorm,one_mul];by_cases ht : H t=0 <;> simp [ht]
  have weighted (t) : (H t:ℂ)*u t=rot*m t := by
    rw [reading]
    by_cases ht : H t=0
    · have hm : m t=0:=norm_eq_zero.mp ((number t).trans ht)
      simp [ht,hm]
    · field_simp [Complex.ofReal_ne_zero.mpr ht]
  have gram := (pole_director_germ pos inj f).self_of_nhds.1
  have cap (t) : H t≤1 := by
    have h1 : H t+(A t 2)^2=1 := by simpa [H,A,horizontalLengthSq,Fin.sum_univ_three,pow_two] using gram t t
    linarith [sq_nonneg (A t 2)]
  have full := (pole_complete_dyad_germ f pos inj).self_of_nhds
  have three (a b : Fin 3) : A i a*A i b+A j a*A j b+A k a*A k b=(1:Mat) a b := by
    have sum := full a b
    rw [Fin.sum_univ_three] at sum
    change A 0 a*A 0 b+A 1 a*A 1 b+A 2 a*A 2 b=_ at sum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp only [Fin.isValue,Fin.reduceFinMk];linear_combination sum)
  have xx:=three 0 0
  have yy:=three 1 1
  have xy:=three 0 1
  norm_num [one_apply] at xx yy xy
  have total : H i+H j+H k=2 := by dsimp [H,horizontalLengthSq];nlinarith only [xx,yy]
  have cancel : m i+m j+m k=0 := by
    apply Complex.ext <;> simp [m,poleHorizontalNumber,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith only [xx,yy,xy]
  apply pole_complementary_angle_algebra (positive i) (cap j) (cap k) total _ (angle i) (angle j) (angle k)
  rw [weighted,weighted,weighted,←mul_add,←mul_add,cancel,mul_zero]

/-- On every signed plane the sum of the physical transverse angles is
quadratic in radius divided by absolute height, before taking any limits. -/
theorem pole_relative_complementarity {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (iso : PoleIsolatedLabel g e i s δ B) :
    ∃ K : ℝ,0≤K ∧ ∀ h : ℝ,0<Real.cos e*h → ∀ p : P,Real.exp (p 0)/|h|≤s → ∀ j k,i≠j → i≠k → j≠k →
      ‖poleFixedAngle g h j p+poleFixedAngle g h k p‖≤K*(Real.exp (p 0)/|h|)^2 := by
  obtain ⟨K,pK,small⟩:=pole_selected_director_tilt pos inj g H iso
  refine ⟨4*K^2,by positivity,?_⟩
  intro h side p cap j k ij ik jk
  have nh : 0 < |h| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt side))
  obtain ⟨t,z,mark,rad,bd⟩:=pole_log_shell_representative w e h |h| side nh le_rfl p
  let y:=p+poleLogShift w t
  let b:=Real.exp t*h
  change ![y 0,y 1,b]=poleUnitLabel z.val at mark
  change poleSideRadius z=Real.exp (y 0) at rad
  have zm : poleSideRadius z≤Real.exp (p 0)/|h|:=rad.le.trans bd
  have a:=small z (zm.trans cap)
  have angle:=pole_fixed_complementary_angles g pos inj b y ij ik jk
  rw [mark] at angle
  rw [pole_fixed_angle_translate g pos inj H j h t,pole_fixed_angle_translate g pos inj H k h t]
  apply angle.trans
  let f:=g.frame (poleUnitLabel z.val)
  have coord (q : Fin 2) : |poleDirector f i f.chart.base.coords q.castSucc|≤K*(Real.exp (p 0)/|h|) :=
    (a q).trans (mul_le_mul_of_nonneg_left zm pK)
  have x:=sq_le_sq' (abs_le.mp (coord 0)).1 (abs_le.mp (coord 0)).2
  have y':=sq_le_sq' (abs_le.mp (coord 1)).1 (abs_le.mp (coord 1)).2
  change 2*((poleDirector f i f.chart.base.coords 0)^2+(poleDirector f i f.chart.base.coords 1)^2)≤_
  change (poleDirector f i f.chart.base.coords 0)^2≤_ at x
  change (poleDirector f i f.chart.base.coords 1)^2≤_ at y'
  nlinarith only [x,y']
end
end Ericksen.Plane.Dilation
