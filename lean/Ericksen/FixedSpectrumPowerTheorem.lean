import Ericksen.RealSturmTarski

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- The Stage 8 two-polynomial power bound holds on the entire bounded
normalized incidence at every admissible fixed spectrum. -/
theorem fixed_spectrum_incidence_power {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) : ∃ C>0,∃ n : ℕ,1≤n ∧ incidencePowerAtSpectrum d C n :=
  incidence_power_of_basic_closed real_compact_polynomial_power pos inj prod

/-- Lemma I.2 with the actual physical factors, both Cartesian derivatives
and a minimizing line. The constant and integer exponent precede the germ,
rate, pair and selected mark. -/
theorem fixed_spectrum_physical_power {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) :
    ∃ C>0,∃ N : ℕ,1≤N ∧ ∀ (f : BasedFrame d) (k : ℝ) (Y D : Generator k),
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) →
      let v:=Y.field f.chart.base.coords
      0<readingLength v → ∃ i : Fin 3,(∀ j,directorSine f v i≤directorSine f v j) ∧
        readingLength (brackets f.state)*readingLength v*directorSine f v i^N≤C*(similarityHS Y+similarityHS D) := by
  obtain ⟨C,pc,n,pn,est⟩:=fixed_spectrum_incidence_power pos inj prod
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),6*n,by omega,?_⟩
  intro f k Y D law v pv
  obtain ⟨j,bound⟩:=physical_alignment_of_polynomial pos inj pc.le est f Y D law pv
  obtain ⟨i,_,least⟩:=Finset.exists_min_image Finset.univ (directorSine f v) Finset.univ_nonempty
  have lo (z) := least z (Finset.mem_univ z)
  refine ⟨i,lo,le_trans ?_ bound⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (lo j) _) (mul_nonneg (Real.sqrt_nonneg _) pv.le)

/-- Quantitative uniform polar alignment. The threshold factor, exponent and
prefactor depend only on the spectrum. The angular distance and the fixed
pair's derivative norm are displayed explicitly, for every lifted longitude. -/
theorem nonremovable_polar_power_rate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) :
    ∃ w>0,∃ A>0,∃ N : ℕ,1≤N ∧ ∀ (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
      (S : C(shellStrip,AmbientGerm (id : V → V))),U.transpose*U=1 → 0<r → (e=0 ∨ e=Real.pi) →
      (∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z)) →
      ¬polarCapExtends d c U r e S → ∀ (z : shellStrip) (f : BasedFrame d),
      f.chart.base.coords=materialShellMark c.sourceCenter U r z → S z∈graph (placed f.chart) univ →
      let s:=|z.val.1-e|
      s≤w/(8*r) → ∃ i,let v:=c.material.field f.chart.base.coords
        (∀ j,directorSine f v i≤directorSine f v j) ∧
        directorSine f v i^N≤A*(similarityHS c.material+similarityHS c.spatial)*s := by
  obtain ⟨C,pc,N,pN,align⟩:=fixed_spectrum_physical_power pos inj prod
  obtain ⟨w,pw,grow⟩:=nonremovable_bracket_growth pos inj
  refine ⟨w,pw,8*C/w,by positivity,N,pN,?_⟩
  intro c U r e S ort pr pole phys obs z f mark rep s small
  obtain ⟨g,m,_,matchG,gr⟩:=section_marked_rep c (S z) (phys z).1 (phys z).2
  have eq:=Germ.coe_eq.mp (rep.2.symm.trans gr.2)
  rw [(phys z).1,←mark] at eq
  have law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (c.material.field y)=c.spatial.field (placed f.chart y) := by
    rw [m,←mark] at matchG
    filter_upwards [eventually_eventually_nhds.mpr eq,matchG] with y near l
    change placed f.chart =ᶠ[𝓝 y] placed g.chart at near
    rw [near.fderiv_eq,near.self_of_nhds];exact l
  have ps : 0<s:=abs_pos.mpr (sub_ne_zero.mpr (by rcases pole with rfl|rfl;exact z.property.1.1.ne';exact z.property.1.2.ne))
  let B:=readingLength (brackets f.state)
  let v:=c.material.field f.chart.base.coords
  let H:=similarityHS c.material+similarityHS c.spatial
  have low : w/(8*r*s)≤B:=((grow c U r e S ort pr pole phys obs z f mark rep).2 small).trans (sup_norm_le_readingLength _)
  have bw : w≤B*(8*r*s):=(div_le_iff₀ (by positivity)).mp low
  have vl : r≤readingLength v:=by dsimp only [v];rw [mark];exact shell_velocity_length_floor c U ort pr z
  obtain ⟨i,least,est⟩:=align f 1 c.material c.spatial law (pr.trans_le vl)
  let t:=directorSine f v i^N
  have pt : 0≤t:=pow_nonneg (Real.sqrt_nonneg _) _
  change B*readingLength v*t≤C*H at est
  refine ⟨i,least,?_⟩
  change t≤8*C/w*H*s
  calc
    t ≤ (8*C*H*s)/w := by
      apply (le_div_iff₀ pw).mpr
      have one:=mul_le_mul_of_nonneg_left bw pt
      have two:=mul_le_mul_of_nonneg_left vl (mul_nonneg (show 0≤B from Real.sqrt_nonneg _) (mul_nonneg pt (mul_nonneg (by norm_num : 0≤(8:ℝ)) ps.le)))
      have three:=mul_le_mul_of_nonneg_right est (mul_nonneg (by norm_num : 0≤(8:ℝ)) ps.le)
      nlinarith only [one,two,three]
    _ = _ := by ring

/-- The powered polar bound gives the explicit Hölder rate in the angular distance. -/
theorem pole_sine_holder_of_power {x A s : ℝ} {N : ℕ} (px : 0≤x) (pA : 0≤A) (ps : 0≤s)
    (pN : 1≤N) (h : x^N≤A*s) : x≤A^((N:ℝ)⁻¹)*s^((N:ℝ)⁻¹) := by
  have root:=Real.rpow_le_rpow (pow_nonneg px N) h (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [Real.pow_rpow_inv_natCast px (by omega : N≠0),Real.mul_rpow pA ps] using root

/-- The least angle sine is bounded by a constant times the angular
distance to the power 1/N, uniformly in lifted longitude and in every
physical representative. The exponent depends only on the spectrum. -/
theorem nonremovable_polar_holder_rate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (prod : (∏ i,d i)=1) :
    ∃ N : ℕ,1≤N ∧ ∀ (c : MaterialCircleBand) (U : Mat) (r e : ℝ)
      (S : C(shellStrip,AmbientGerm (id : V → V))),U.transpose*U=1 → 0<r → (e=0 ∨ e=Real.pi) →
      (∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z)) →
      ¬polarCapExtends d c U r e S → ∃ A>0,∃ η>0,∀ (z : shellStrip) (f : BasedFrame d),
      f.chart.base.coords=materialShellMark c.sourceCenter U r z → S z∈graph (placed f.chart) univ →
      let s:=|z.val.1-e|
      s≤η → ∃ i,let v:=c.material.field f.chart.base.coords
        (∀ j,directorSine f v i≤directorSine f v j) ∧ directorSine f v i≤A*s^((N:ℝ)⁻¹) := by
  obtain ⟨w,pw,B,pB,N,pN,rate⟩:=nonremovable_polar_power_rate pos inj prod
  refine ⟨N,pN,?_⟩
  intro c U r e S ort pr pole phys obs
  let M:=B*(similarityHS c.material+similarityHS c.spatial)
  have nn : 0≤M:=mul_nonneg pB.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨max 1 (M^((N:ℝ)⁻¹)),lt_of_lt_of_le zero_lt_one (le_max_left ..),w/(8*r),by positivity,?_⟩
  intro z f mark rep s small
  obtain ⟨i,least,h⟩:=rate c U r e S ort pr pole phys obs z f mark rep small
  have posS : 0≤s:=abs_nonneg _
  exact ⟨i,least,(pole_sine_holder_of_power (Real.sqrt_nonneg _) nn posS pN h).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg posS _))⟩

end
end Ericksen.Plane.Dilation
