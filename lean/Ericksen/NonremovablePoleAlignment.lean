import Ericksen.CompactMeasuredAlignment

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- The Euclidean length majorizes the finite product norm used for the bracket blow-up. -/
theorem sup_norm_le_readingLength {n} (v : Vec n) : ‖v‖≤readingLength v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have h:=Finset.single_le_sum (f:=fun j=>(v j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  have sum : readingLength v^2=∑ j,(v j)^2:=by simpa only [dotProduct,pow_two] using readingLength_sq v
  rw [Real.norm_eq_abs]
  change |v i|≤readingLength v
  apply le_of_sq_le_sq _ (show 0≤readingLength v from Real.sqrt_nonneg _)
  exact (sq_abs (v i)).le.trans (h.trans_eq sum.symm)

/-- The velocity of a centered unit-rate proper similarity on the physical shell
has Euclidean length at least its radius, at every angle and longitude. -/
theorem shell_velocity_length_floor (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1)
    {r : ℝ} (pr : 0<r) (z : shellStrip) :
    r≤readingLength (c.material.field (materialShellMark c.sourceCenter U r z)) := by
  let v:=materialShellMark c.sourceCenter U r z-c.sourceCenter
  let E:=U.mulVec (polarDirections z.val.1 z.val.2 0)
  have unit : dotProduct E E=1:=by simpa [E] using sphere_row_dot (polar_directions_orthogonal U ort z.val.1 z.val.2) 0 0
  have val : v=r • E:=by simp [v,E,materialShellMark,shellPoint]
  have sq : dotProduct v v=r^2:=by rw [val,smul_dotProduct,dotProduct_smul,unit];simp [smul_eq_mul,pow_two]
  have speed : c.material.field (materialShellMark c.sourceCenter U r z)=v+c.material.rotation v:=
    proper_centered_velocity _ _ _ c.source_zero
  have cross:=c.material.skew v v
  change dotProduct _ _ + dotProduct _ _=0 at cross
  have norm:=readingLength_sq (v+c.material.rotation v)
  simp only [add_dotProduct,dotProduct_add,sq] at norm
  have nn : 0≤dotProduct (c.material.rotation v) (c.material.rotation v):=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
  rw [speed]
  nlinarith [show 0≤readingLength (v+c.material.rotation v) from Real.sqrt_nonneg _]

/-- At a genuinely nonremovable pole the least line-angle sine tends to zero
uniformly in the lifted longitude and in the physical representative. This
conclusion is qualitative and does not assume the compact polynomial power law. -/
theorem nonremovable_uniform_line_alignment {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (U : Mat) {r e : ℝ} (ort : U.transpose*U=1) (pr : 0<r) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V → V)))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (obstruction : ¬polarCapExtends d c U r e S) {ε : ℝ} (pe : 0<ε) :
    ∃ η>0,∀ (z : shellStrip) (f : BasedFrame d),f.chart.base.coords=materialShellMark c.sourceCenter U r z →
      S z∈graph (placed f.chart) univ → |z.val.1-e|<η →
      ∃ i,directorSine f (c.material.field f.chart.base.coords) i<ε := by
  obtain ⟨w,pw,grow⟩:=nonremovable_bracket_growth pos inj
  obtain ⟨δ,pδ,align⟩:=physical_uniform_alignment pos inj pe
  let a:=w/(8*r)
  let H:=similarityHS c.material+similarityHS c.spatial
  have hm : 0<H+1:=by dsimp [H];linarith [show 0≤similarityHS c.material from Real.sqrt_nonneg _,show 0≤similarityHS c.spatial from Real.sqrt_nonneg _]
  have pa : 0<a:=div_pos pw (by positivity)
  refine ⟨min a (δ*r*a/(H+1)),lt_min pa (div_pos (by positivity) hm),?_⟩
  intro z f mark rep small
  let s:=|z.val.1-e|
  have ps : 0<s:=abs_pos.mpr (sub_ne_zero.mpr (by rcases pole with rfl|rfl;exact z.property.1.1.ne';exact z.property.1.2.ne))
  obtain ⟨k,m,_,matchK,gr⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
  have eq:=Germ.coe_eq.mp (rep.2.symm.trans gr.2)
  rw [(phys z).1,←mark] at eq
  have law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (c.material.field y)=c.spatial.field (placed f.chart y):=by
    rw [m,←mark] at matchK
    filter_upwards [eventually_eventually_nhds.mpr eq,matchK] with y near law
    change placed f.chart =ᶠ[𝓝 y] placed k.chart at near
    rw [near.fderiv_eq,near.self_of_nhds];exact law
  have low:=((grow c U r e S ort pr pole phys obstruction z f mark rep).2 (lt_min_iff.mp small).1.le).trans (sup_norm_le_readingLength _)
  rw [←div_div] at low
  change a/s≤_ at low
  let B:=readingLength (brackets f.state)
  have lb : a≤B*s:=(div_le_iff₀ ps).mp low
  have pB : 0<B:=(div_pos pa ps).trans_le low
  have rl : r≤readingLength (c.material.field f.chart.base.coords):=mark ▸ shell_velocity_length_floor c U ort pr z
  apply align f 1 c.material c.spatial law pB (pr.trans_le rl)
  have high : s*(H+1)<δ*r*a:=(lt_div_iff₀ hm).mp (lt_min_iff.mp small).2
  have rhs:=mul_le_mul_of_nonneg_left lb (mul_pos pδ pr).le
  have h : H*s<δ*(B*r)*s:=by nlinarith only [high,rhs,ps]
  exact (lt_of_mul_lt_mul_right h ps.le).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rl pB.le) pδ.le)

end
end Ericksen.Plane.Dilation
