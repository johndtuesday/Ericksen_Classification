import Ericksen.AlignmentDilation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Simultaneous physical normalization at a nonzero bracket and a nonzero material velocity.
The resulting chart has unit Euclidean bracket and velocity, identical line sines and both
derivative norms divided by the product of the original bracket and speed. -/
theorem normalize_alignment_mark {d : V} (f : BasedFrame d) {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (pB : 0<readingLength (brackets f.state)) (pL : 0<readingLength (Y.field f.chart.base.coords)) :
    let B:=readingLength (brackets f.state)
    let L:=readingLength (Y.field f.chart.base.coords)
    let a:=(B*L)⁻¹
    ∃ (h : BasedFrame d) (P Q : Generator (a*k)),
      (∀ᶠ y in 𝓝 h.chart.base.coords,fderiv ℝ (placed h.chart) y (P.field y)=Q.field (placed h.chart y)) ∧
      readingLength (brackets h.state)=1 ∧ readingLength (P.field h.chart.base.coords)=1 ∧
      P.field h.chart.base.coords=L⁻¹ • Y.field f.chart.base.coords ∧
      (∀ i,directorSine h (P.field h.chart.base.coords) i=directorSine f (Y.field f.chart.base.coords) i) ∧
      similarityHS P=a*similarityHS Y ∧ similarityHS Q=a*similarityHS D := by
  intro B L a
  have b : 0<B:=pB
  have l : 0<L:=pL
  let t:=B⁻¹
  have pt : 0<t:=inv_pos.mpr b
  have pa : 0<a:=inv_pos.mpr (mul_pos b l)
  let h:=dilationFrame f t pt.ne'
  let P:=rulerSimilarity Y t a
  let Q:=rulerSimilarity D t a
  have v : P.field h.chart.base.coords=L⁻¹ • Y.field f.chart.base.coords := by
    change (rulerSimilarity Y t a).field (t⁻¹ • f.chart.base.coords)=_
    rw [rulerSimilarity_field _ pt.ne',smul_inv_smul₀ pt.ne',smul_smul]
    congr 1
    dsimp [a,t]; field_simp
  have len : readingLength (P.field h.chart.base.coords)=1 := by
    rw [v,readingLength_smul (inv_pos.mpr l).le];exact inv_mul_cancel₀ l.ne'
  refine ⟨h,P,Q,rulerSimilarity_match f pt.ne' a Y D law,?_,len,v,?_,rulerSimilarity_hs Y t pa.le,rulerSimilarity_hs D t pa.le⟩
  · rw [show brackets h.state=t • brackets f.state from dilationFrame_brackets ..,readingLength_smul pt.le]
    exact inv_mul_cancel₀ b.ne'
  · intro i
    unfold directorSine
    rw [len,inv_one,one_smul,v,show materialColumns h h.point=materialColumns f f.point from dilation_material_directors f pt.ne']

/-- The only remaining power estimate on physical marks has both norms normalized to one
and the common rate bounded by one. Its constants precede the choice of mark and rate. -/
def normalizedPowerAtSpectrum (d : V) (C : ℝ) (N : ℕ) : Prop :=
  ∀ (f : BasedFrame d) (k : ℝ) (Y D : Generator k),
    (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) →
    readingLength (brackets f.state)=1 → readingLength (Y.field f.chart.base.coords)=1 → |k|≤1 →
    ∃ i : Fin 3,directorSine f (Y.field f.chart.base.coords) i ^ N ≤ C*(similarityHS Y+similarityHS D)

/-- For absolute rate at least one and unit material speed the normalized estimate holds
with constant one, for every principal line and every natural exponent. -/
theorem large_rate_alignment {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) {k : ℝ} (P Q : Generator k) (L : readingLength (P.field f.chart.base.coords)=1)
    (big : 1≤|k|) (N : ℕ) (i : Fin 3) :
    directorSine f (P.field f.chart.base.coords) i ^ N ≤ similarityHS P+similarityHS Q := by
  obtain ⟨nn,le⟩:=directorSine_bounds f pos inj (L ▸ zero_lt_one) i
  exact (pow_le_one₀ nn le).trans ((big.trans (similarityHS_ge_rate P)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

/-- Restore the precise factor B times material speed in the unnormalized inequality.
The uniform constant is max C 1, for all physical marks including zero brackets. -/
theorem restore_alignment_at_spectrum {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {C : ℝ} {N : ℕ} (estimate : normalizedPowerAtSpectrum d C N)
    (f : BasedFrame d) {k : ℝ} (Y D : Generator k)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y))
    (pL : 0<readingLength (Y.field f.chart.base.coords)) :
    ∃ i : Fin 3,readingLength (brackets f.state)*readingLength (Y.field f.chart.base.coords)*
      directorSine f (Y.field f.chart.base.coords) i ^ N ≤ max C 1*(similarityHS Y+similarityHS D) := by
  let B:=readingLength (brackets f.state)
  let L:=readingLength (Y.field f.chart.base.coords)
  have rhs : 0≤similarityHS Y+similarityHS D:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have bigC : 0<max C 1:=zero_lt_one.trans_le (le_max_right ..)
  by_cases pb : 0<B
  · have pl : 0<L:=pL
    let a:=(B*L)⁻¹
    obtain ⟨h,P,Q,matchLaw,b,l,_,angles,ds,dt⟩:=normalize_alignment_mark f Y D law pb pL
    have rateBound : ∃ i : Fin 3,directorSine h (P.field h.chart.base.coords) i^N≤max C 1*(similarityHS P+similarityHS Q) := by
      have hn : 0≤similarityHS P+similarityHS Q:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      by_cases small : |a*k|≤1
      · obtain ⟨i,hi⟩:=estimate h _ P Q matchLaw b l small
        exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)⟩
      · exact ⟨0,(large_rate_alignment pos inj h P Q l (le_of_not_ge small) N 0).trans (le_mul_of_one_le_left hn (le_max_right ..))⟩
    obtain ⟨i,hi⟩:=rateBound
    rw [angles,ds,dt,←mul_add] at hi
    refine ⟨i,?_⟩
    have t:=mul_le_mul_of_nonneg_left hi (mul_pos pb pl).le
    change B*L*_≤_
    convert t using 1
    change _=B*L*(max C 1*((B*L)⁻¹*_))
    field_simp
  · have z : readingLength (brackets f.state)=0:=le_antisymm (le_of_not_gt pb) (Real.sqrt_nonneg _)
    exact ⟨0,by rw [z,zero_mul,zero_mul]; exact mul_nonneg bigC.le rhs⟩

end
end Ericksen.Plane.Dilation
