import Ericksen.ContractibleLatitude

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval

/-- On a material sphere of radius r, the Cartesian supremum norm of the
centered point lies between r/3 and r, uniformly over the ruler. -/
theorem shell_radius_comparison (q : V) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (hr : 0<r) (s t : ℝ) :
    let v:=shellPoint q U r s t-q
    ‖v‖≤r ∧ r≤3*‖v‖ := by
  let E:=U.mulVec (polarDirections s t 0)
  have sq : dot E E=1:=by simpa [E] using sphere_row_dot (polar_directions_orthogonal U ort s t) 0 0
  have le : ‖E‖≤1:=norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using sq)
  have b:=material_abs_dot_bound E E;rw [sq,abs_one] at b
  have low : 1≤3*‖E‖:=by nlinarith only [b,mul_nonneg (norm_nonneg E) (sub_nonneg.mpr le)]
  have dx : ‖shellPoint q U r s t-q‖=r*‖E‖:=by simp [shellPoint,E,norm_smul,abs_of_pos hr]
  dsimp only;rw [dx];exact ⟨mul_le_of_le_one_right hr.le le,by nlinarith only [mul_le_mul_of_nonneg_left low hr.le]⟩

/-- Uniform bracket bound for actual physical marks in a compact material
band off the rotation axis. Each individual germ supplies its own filled-in
spherical disk and a periodic rim of full germs. The sphere radius may vary from mark to mark. The two specified
force slopes are fixed throughout the family. -/
theorem uniform_off_axis_physical_marks {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : MaterialCircleBand) :
    ∃ M>0,∀ f : BasedFrame d,f.chart.base.coords-c.sourceCenter∈c.band →
      materialSlopePair f c.material c.spatial=(c.forwardSlope,c.inverseSlope) →
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (c.material.field y)=c.spatial.field (placed f.chart y)) →
      ‖brackets f.state‖<M := by
  obtain ⟨δ,pδ,tube⟩:=c.compact_band.exists_cthickening_subset_open
    (isOpen_ne_fun c.material.rotation.continuous continuous_const) c.off_axis
  obtain ⟨m,upper⟩:=c.compact_band.exists_bound_of_continuousOn (f:=fun z : V=>z) continuousOn_id
  let H:=3*|m|+1
  have pH : 0<H:=by dsimp [H];positivity
  let a:=min 1 (δ/(4*H))
  have pa : 0<a:=lt_min one_pos (div_pos pδ (by positivity))
  have sa:=Real.sin_pos_of_pos_of_lt_pi pa ((min_le_left ..).trans_lt (by linarith [Real.pi_gt_three] : 1<Real.pi))
  have width : a*(4*H)≤δ:=(le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let b : MaterialCircleBand := { c with
    band:=cthickening δ c.band,compact_band:=c.compact_band.cthickening,off_axis:=fun _ hz=>tube hz,
    accelerationBound:=1/(δ*Real.sin a) }
  obtain ⟨M,pM,test⟩:=material_closed_circle_bound pos inj b
  refine ⟨M,pM,?_⟩;intro f member slope law
  let v:=f.chart.base.coords-c.sourceCenter
  obtain ⟨U,r,s,t,_,ort,_,_,_,hr,_,atF⟩:=off_axis_shell_exists c.material c.sourceCenter _ (c.off_axis _ member)
  obtain ⟨W,oW,hit⟩:=tilt_ruler_through_mark c.sourceCenter U ort r s t a
  have mark:=atF.trans hit.symm
  have norms:=shell_radius_comparison c.sourceCenter U ort hr s t
  rw [←atF] at norms
  have small : r≤H := by
    have h:=upper _ member;dsimp [H];linarith [norms.2,le_abs_self m]
  have low : δ≤r := by
    by_contra! lt
    have zero : (0:V)∈cthickening δ c.band:=mem_cthickening_of_dist_le 0 v δ _ member
      (by rw [dist_zero_left];exact norms.1.trans lt.le)
    exact (tube zero) (map_zero _)
  have inside (v₁ : I) (φ : ℝ) : shellPoint c.sourceCenter W r (v₁.val*a) φ-c.sourceCenter∈b.band := by
    apply mem_cthickening_of_dist_le _ v δ _ member
    change dist (_-c.sourceCenter) (f.chart.base.coords-c.sourceCenter)≤δ
    rw [dist_sub_right,mark]
    apply (dist_triangle _ (shellPoint c.sourceCenter W r 0 0) _).trans
    rw [dist_comm (shellPoint _ _ _ 0 0)]
    have h:=shell_pole_distance c.sourceCenter W oW hr (Or.inl rfl) (v₁.val*a) φ
    have j:=shell_pole_distance c.sourceCenter W oW hr (Or.inl rfl) a 0
    rw [sub_zero,abs_of_nonneg (mul_nonneg v₁.property.1 pa.le)] at h
    rw [sub_zero,abs_of_pos pa] at j
    nlinarith only [h,j,width,mul_le_mul_of_nonneg_right small pa.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pa.le v₁.property.2) hr.le,mul_nonneg pH.le pa.le]
  have rim s : shellPoint c.sourceCenter W r a s-c.sourceCenter∈b.band:=by simpa using inside 1 s
  let R:=r*Real.sin a
  obtain ⟨L,per,curve⟩:=latitude_material_loop b W oW hr sa (fun s=>rim (s/R))
    (one_div_le_one_div_of_le (mul_pos pδ sa) (mul_le_mul_of_nonneg_right low sa.le))
  obtain ⟨A,period,first,phys⟩:=latitude_rim_development pos inj b W oW hr sa (fun t s=>b.off_axis _ (inside t s))
    (placed f.chart) ⟨f,mark,EventuallyEq.rfl,slope,by rw [←mark];exact law⟩
  obtain ⟨reads,read⟩:=section_circle_readings inj b L A (per.symm ▸ period)
    (fun t=>⟨(phys t).1.trans (curve t).symm,(phys t).2⟩)
  have m : f.chart.base.coords=L.point 0:=by rw [curve];simpa using mark
  have gr : A 0∈graph (placed f.chart) univ := by
    rw [first]
    have an:=material_realized_analytic pos inj (c:=c) (F:=placed f.chart)
      (x:=f.chart.base.coords) ⟨f,rfl,EventuallyEq.rfl,slope,law⟩
    apply (sheet_graph (mark:=(id : V → V)) _ _ _ _).mpr ⟨mem_univ _,EventuallyEq.rfl⟩
    simpa [mark] using an
  exact (read f m gr) ▸ test reads 0

end
end Ericksen.Plane.Dilation
