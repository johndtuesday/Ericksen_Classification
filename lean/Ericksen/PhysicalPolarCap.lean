import Ericksen.RotatingQuotientPoles

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval

/-- In any orthogonal ruler a spherical meridian travels at Cartesian
speed at most the radius, including either endpoint. -/
theorem shell_meridian_distance (q : V) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (hr : 0<r)
    (a b φ : ℝ) : dist (shellPoint q U r a φ) (shellPoint q U r b φ)≤r*|a-b| := by
  let L:=r • Cartesian.linear U
  let f:=fun t=>q+L (polarDirections t φ 0)
  have jets (s) : HasDerivAt f (L (polarDirections s φ 1)) s :=
    (L.hasFDerivAt.comp_hasDerivAt s (polar_meridian_jets s φ).1).const_add q
  have lip : LipschitzWith (⟨r,hr.le⟩ : NNReal) f := lipschitzWith_of_nnnorm_deriv_le
    (fun s=>(jets s).differentiableAt) (fun s=>by
      change ‖deriv f s‖≤r
      rw [(jets s).deriv]
      have unit:=sphere_row_dot (polar_directions_orthogonal U ort s φ) 1 1
      have le : ‖U.mulVec (polarDirections s φ 1)‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two] using unit)
      change ‖r • Cartesian.linear U _‖≤r
      rw [norm_smul,Real.norm_of_nonneg hr.le,Cartesian.linear_apply]
      exact mul_le_of_le_one_right hr.le le)
  exact lip.dist_le_mul a b

/-- All longitudes have the same Cartesian pole. The distance estimate is
uniform even for a longitude varying with colatitude. -/
theorem shell_pole_distance (q : V) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (hr : 0<r)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (s t : ℝ) :
    dist (shellPoint q U r s t) (shellPoint q U r e 0)≤r*|s-e| := by
  have eq : shellPoint q U r e t=shellPoint q U r e 0 := by
    have row : polarDirections e t 0=polarDirections e 0 0 := by
      funext j;rcases pole with rfl|rfl <;> fin_cases j <;> simp [polarDirections]
    simp only [shellPoint,row]
  rw [←eq];exact shell_meridian_distance q U ort hr s e t

/-- Straight paths in the unwrapped angular coordinates stay in the
same small cap, however far apart the two longitudes are. -/
theorem shell_segment_in_cap (b z : shellStrip) (t : I) {e δ : ℝ}
    (hb : |b.val.1-e|<δ) (hz : |z.val.1-e|<δ) :
    |(shellSegment b t z).val.1-e|<δ := by
  change |(1-(t:ℝ))*b.val.1+(t:ℝ)*z.val.1-e|<δ
  have mix : (1-(t:ℝ))*b.val.1+(t:ℝ)*z.val.1-e=(1-(t:ℝ))*(b.val.1-e)+(t:ℝ)*(z.val.1-e):=by ring
  rw [mix,abs_lt] 
  have a:=abs_lt.mp hb;have h:=abs_lt.mp hz
  constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (le_max_left |b.val.1-e| |z.val.1-e|)),
    mul_nonneg t.property.1 (sub_nonneg.mpr (le_max_right |b.val.1-e| |z.val.1-e|)),
    mul_le_mul_of_nonneg_left (le_abs_self (b.val.1-e)) (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left (le_abs_self (z.val.1-e)) t.property.1,
    mul_le_mul_of_nonneg_left (neg_le_abs (b.val.1-e)) (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left (neg_le_abs (z.val.1-e)) t.property.1,max_lt hb hz]

/-- A physical frame at the Cartesian pole represents every full ambient
germ of the section on a nonempty-width lifted cap. -/
def polarCapExtends (d : V) (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) : Prop :=
  ∃ (h : BasedFrame d) (δ : ℝ),0<δ ∧ h.chart.base.coords=shellPoint c.sourceCenter U r e 0 ∧
    materialSlopePair h c.material c.spatial=(c.forwardSlope,c.inverseSlope) ∧
    (∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (c.material.field y)=c.spatial.field (placed h.chart y)) ∧
    ∀ z : shellStrip,|z.val.1-e|<δ → S z∈graph (placed h.chart) univ

/-- An analytic chart on a neighborhood of an entire cap agrees with the
section there as soon as one ambient germ agrees. Path uniqueness takes
place in the separated space of full analytic germs. -/
theorem full_germ_on_polar_cap (q : V) (U : Mat) (r e δ : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (base : ∀ z,(S z).base=materialShellMark q U r z)
    (F : V → V) (reg : ∀ z : shellStrip,|z.val.1-e|<δ → AnalyticAt ℝ F (materialShellMark q U r z))
    (b : shellStrip) (hb : |b.val.1-e|<δ) (seed : S b∈graph F univ) :
    ∀ z : shellStrip,|z.val.1-e|<δ → S z∈graph F univ := by
  intro z hz
  let path : C(I,shellStrip):=⟨fun t=>shellSegment b t z,(shell_segment_continuous b).comp (continuous_id.prodMk continuous_const)⟩
  let x:=materialShellMark q U r
  have pa : path 0=b:=by apply Subtype.ext;simp [path,shellSegment]
  have pb : path 1=z:=by apply Subtype.ext;simp [path,shellSegment]
  have atPath (t : I) := reg (path t) (shell_segment_in_cap b z t hb hz)
  have cont : Continuous (fun t=>sheet (mark:=(id : V → V)) F (x (path t))) :=
    (sheet_continuousOn continuous_id F).comp_continuous ((material_shell_mark_continuous ..).comp path.continuous) atPath
  have one : sheet F (x b)=S b:= by
    change sheet F (materialShellMark q U r b)=_;rw [←base b];exact sheet_eq _ F (by rw [base];exact reg b hb) seed.2
  have all : (fun t=>sheet F (x (path t)))=fun t=>S (path t) := by
    refine (base_separated continuous_id).eq_of_comp_eq (base_localHomeomorph continuous_id).isLocallyInjective cont
      (S.continuous.comp path.continuous) (funext fun t=>(sheet_base ..).trans (base _).symm) 0 ?_
    simpa only [pa] using one
  have endEq:=congrFun all 1;change sheet F (x (path 1))=S (path 1) at endEq;rw [pb] at endEq
  rw [←endEq];exact (sheet_graph (mark:=(id : V → V)) (x:=x z) F (reg z hz) F univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩

end
end Ericksen.Plane.Dilation
