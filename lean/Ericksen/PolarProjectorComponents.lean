import Ericksen.MarkedAngularSpectralPole

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm

/-- The transverse component of a unit line is controlled by its sine to the
normalized velocity and by the transverse part of the velocity itself. Cartesian
dot products use the Euclidean metric; the error norm is the coordinate sup norm. -/
theorem director_transverse_bound (a v n w : V) (unit : dot a a=1) (speed : 1≤readingLength v)
    (perp : dot n w=0) (size : ‖w‖≤1) :
    |dot a w|≤3*readingLength (crossProduct ((readingLength v)⁻¹ • v) a)+3*‖v-n‖ := by
  let u:=(readingLength v)⁻¹ • v
  let t:=dotProduct u a
  let h:=a-t • u
  have pv : 0<readingLength v:=zero_lt_one.trans_le speed
  have uu : dotProduct u u=1:=by
    simp only [u,smul_dotProduct,dotProduct_smul,smul_eq_mul,←readingLength_sq]
    field_simp;ring
  have s2:=readingLength_sq (crossProduct u a)
  rw [cross_dot_cross,uu,show dotProduct a a=1 from unit,dotProduct_comm a u] at s2
  have ht : |t|≤1:=by dsimp [t];nlinarith [sq_abs (dotProduct u a),abs_nonneg (dotProduct u a),sq_nonneg (readingLength (crossProduct u a))]
  have resid : readingLength h=readingLength (crossProduct u a):=by
    have hs:=readingLength_sq h
    simp only [h,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,uu,
      dotProduct_comm a u,show dotProduct a a=1 from unit,←show dotProduct u a=t from rfl] at hs
    apply (sq_eq_sq₀ (by exact Real.sqrt_nonneg _ : 0≤readingLength h)
      (by exact Real.sqrt_nonneg _ : 0≤readingLength (crossProduct u a))).mp
    linarith
  have hdot : |dot h w|≤3*readingLength (crossProduct u a):=calc
    _ ≤ 3*‖h‖*‖w‖:=material_abs_dot_bound h w
    _ ≤ 3*readingLength h*1:=mul_le_mul (mul_le_mul_of_nonneg_left (sup_norm_le_readingLength h) (by norm_num)) size (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = _:=by rw [resid,mul_one]
  have vw : dot v w=dot (v-n) w:=by change dotProduct v w=dotProduct (v-n) w;rw [sub_dotProduct,show dotProduct n w=0 from perp,sub_zero]
  have udot : |dot u w|≤3*‖v-n‖:=calc
    _ = (readingLength v)⁻¹*|dot (v-n) w|:=by
      rw [←vw]
      change |dotProduct ((readingLength v)⁻¹ • v) w|=_
      rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr pv.le)]
      rfl
    _ ≤ 1*(3*‖v-n‖*1):=by
      apply mul_le_mul (inv_le_one_of_one_le₀ speed) _ (abs_nonneg _) zero_le_one
      exact (material_abs_dot_bound _ _).trans (mul_le_mul_of_nonneg_left size (by positivity))
    _ = _:=by ring
  have decomp : dot a w=dot h w+t*dot u w:=by
    change dotProduct a w=dotProduct (a-t • u) w+t*dotProduct u w
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul];ring
  rw [decomp]
  exact (abs_add_le ..).trans (add_le_add hdot (by rw [abs_mul];exact (mul_le_mul ht udot (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))

/-- The selected principal director on the unit shell has uniformly small readings in
every direction perpendicular to the limiting axis. The power is the one from Lemma I.2. -/
theorem polar_transverse_readings {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (src : c.sourceCenter=0) (U : Mat) (ort : U.transpose*U=1) {e : ℝ} (pole : e=0 ∨ e=Real.pi)
    (axial : c.material.rotation (angularSphereMap U ort (e,0)).val=0) (S : C(shellStrip,AmbientGerm (id : V→V)))
    (G : shellStrip→V) {N : ℕ} (pN : 1≤N) {i : Fin 3} {K η : ℝ} (rate : polarSpectralRates d c U 1 e S G N i K η) :
    ∃ L>0,∀ (z : shellStrip) (f : BasedFrame d),f.chart.base.coords=materialShellMark c.sourceCenter U 1 z →
      S z∈graph (placed f.chart) univ → |z.val.1-e|≤min η 1 → ∀ w : V,
      dot (angularSphereMap U ort (e,0)).val w=0 → ‖w‖≤1 →
        |dot (materialColumns f f.point i) w|≤L*|z.val.1-e|^((N:ℝ)⁻¹) := by
  let A:=properIncrement c.material
  refine ⟨3*(|K|+‖A‖+1),by positivity,?_⟩
  intro z f mark rep small w perp size
  let n:=(angularSphereMap U ort (e,0)).val
  let x:=f.chart.base.coords
  let v:=c.material.field x
  let s:=|z.val.1-e|
  have speed : 1≤readingLength v:=by
    change 1≤readingLength (c.material.field f.chart.base.coords)
    rw [mark];exact shell_velocity_length_floor c U ort zero_lt_one z
  have one : dot (materialColumns f f.point i) (materialColumns f f.point i)=1:=by
    have gr:=(radius_ruler_mark f zero_lt_one pos inj).2.1.2.2.1
    rw [columns_at_mark] at gr
    simpa [dot,dotProduct] using gr i i
  have ctr : c.material.field 0=0:=src ▸ c.source_zero
  have readA (y : V) : c.material.field y=A y:=by simpa using proper_center_increment c.material 0 y ctr
  have atPole : A n=n:=by change n+c.material.rotation n=n;rw [axial,add_zero]
  have dx : ‖x-n‖≤s:=by
    change dist f.chart.base.coords n≤s
    rw [mark,src];simpa [s] using shell_pole_distance 0 U ort zero_lt_one pole z.val.1 z.val.2
  have err : ‖v-n‖≤‖A‖*s:=calc
    _ = ‖A (x-n)‖:=by rw [map_sub,atPole,←readA]
    _ ≤ ‖A‖*s:=(A.le_opNorm _).trans (mul_le_mul_of_nonneg_left dx (norm_nonneg _))
  have rate_:= (rate z f mark rep (small.trans (min_le_left ..))).2.1
  have trans_:=director_transverse_bound _ v n w one speed perp size
  change |dot (materialColumns f f.point i) w|≤3*directorSine f v i+3*‖v-n‖ at trans_
  have p : s≤s^((N:ℝ)⁻¹):=Real.self_le_rpow_of_le_one (abs_nonneg _) (small.trans (min_le_right ..))
    (inv_le_one_of_one_le₀ (by exact_mod_cast pN))
  have p0:=Real.rpow_nonneg (show 0≤s from abs_nonneg _) ((N:ℝ)⁻¹)
  have ang : directorSine f v i≤|K| *s^((N:ℝ)⁻¹):=rate_.trans (mul_le_mul_of_nonneg_right (le_abs_self K) p0)
  have er:=err.trans (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  change _≤3*(|K|+‖A‖+1)*s^((N:ℝ)⁻¹)
  linarith
end
end Ericksen.Plane.Dilation
