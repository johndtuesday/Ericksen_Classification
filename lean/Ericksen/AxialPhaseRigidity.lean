import Ericksen.GlobalPhaseUniqueness
import Ericksen.QuotientAxialFlux

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- Covariance of the actual weighted divergence under an axial translation
that preserves the mobility on the open half-plane. -/
theorem weighted_divergence_axial_translate {A : P → Fin 2 → Fin 2 → ℝ} (ψ : P → ℝ)
    (s : ℝ) (invariant : ∀ y : P, 0 < y 0 → A (y+![0,s]) = A y)
    {y : P} (hy : 0 < y 0) :
    weightedFluxDivergence A (fun z => ψ (z+![0,s])) y =
      weightedFluxDivergence A ψ (y+![0,s]) := by
  have nh : {z : P | 0 < z 0} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy
  apply Finset.sum_congr rfl
  intro i _
  have same : (fun z : P => (z 0)^3*quotientFlux A (fun q => ψ (q+![0,s])) i z)
      =ᶠ[𝓝 y] (fun z : P => (fun q : P => (q 0)^3*quotientFlux A ψ i q) (z+![0,s])) := by
    filter_upwards [nh] with z hz
    have rad : (z+![0,s]) 0 = z 0 := by simp
    simp only [quotientFlux, fderiv_comp_add_right (f := ψ) ![0,s], invariant z hz, rad]
  rw [same.fderiv_eq, fderiv_comp_add_right
    (f := fun q : P => (q 0)^3*quotientFlux A ψ i q) ![0,s]]

/-- A globally height-independent symmetric elliptic mobility and a constant
pressure source force the phase itself, and its full differential, to be
invariant under all axial translations. The C/r bound at large radius
eliminates the additive constant allowed by phase uniqueness. -/
theorem phase_axial_translation_invariant {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    {H C lo k : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hlo : 0 < lo)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = k*y 0)
    (invariant : ∀ (s : ℝ) (y : P), 0 < y 0 → A (y+![0,s]) = A y)
    (s : ℝ) {y : P} (hy : 0 < y 0) :
    ψ (y+![0,s]) = ψ y ∧ fderiv ℝ ψ (y+![0,s]) = fderiv ℝ ψ y := by
  let φ := fun y : P => ψ (y+![0,s])
  have radiusEq (q : P) : (q+![0,s]) 0 = q 0 := by simp
  have shifted : ContDiffOn ℝ 2 φ {y | 0 < y 0} :=
    reg.comp (f := fun y : P => y+![0,s]) (contDiff_id.add contDiff_const).contDiffOn
      (fun q hq => show 0 < (q+![0,s]) 0 by rwa [radiusEq])
  have gφ : halfPlaneGradientBound φ C := by
    intro q hq
    simpa only [φ,fderiv_comp_add_right (f := ψ) ![0,s],radiusEq] using grad (q+![0,s]) (by rwa [radiusEq])
  have eqn (q : P) (hq : 0 < q 0) : weightedFluxDivergence A φ q = weightedFluxDivergence A ψ q := by
    rw [weighted_divergence_axial_translate ψ s (invariant s) hq, source _ (by rwa [radiusEq]),
      source q hq,radiusEq]
  obtain ⟨⟨b,eq⟩,deq⟩ := global_phase_unique_at_common_source hH hC hC hlo ha sa ell shifted reg gφ grad eqn
  have representation (r : ℝ) : (![r,0]+![0,s] : P) = ![r,s] := by ext i; fin_cases i <;> simp
  have big (r : ℝ) (hr : 0 < r) : |b| ≤ (C/r)*|s| := by
    have diff : ψ ![r,s]-ψ ![r,0] = b := by
      have atLine := eq (x := (![r,0] : P)) hr
      simpa only [Pi.sub_apply,φ,representation] using atLine
    rw [← diff]
    simpa using phase_axial_difference hC (reg.differentiableOn (by norm_num)) grad hr 0 s
  have vanishes : b = 0 := by
    have decay : Tendsto (fun r : ℝ => (C/r)*|s|) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero).mul
        (tendsto_const_nhds (x := |s|))
    have upper : |b| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds decay
      ((eventually_gt_atTop (0 : ℝ)).mono big)
    exact abs_nonpos_iff.mp upper
  have val : φ y-ψ y = b := eq hy
  exact ⟨sub_eq_zero.mp (val.trans vanishes),by simpa only [φ,fderiv_comp_add_right (f := ψ) ![0,s]] using deq y hy⟩

/-- In the axially invariant case of §H.6.6 the axial phase derivative is
zero and the radial physical current equals k r/2 pointwise. -/
theorem invariant_mobility_radial_law {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    {H C lo k : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hlo : 0 < lo)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = k*y 0)
    (invariant : ∀ (s : ℝ) (y : P), 0 < y 0 → A (y+![0,s]) = A y)
    {r : ℝ} (hr : 0 < r) (z : ℝ) :
    fderiv ℝ ψ ![r,z] (basisVector 1) = 0 ∧ physicalQuotientCurrent A ψ ![r,z] 0 = k*r/2 := by
  have points (s : ℝ) : (![r,0]+![0,s] : P) = ![r,s] := by ext i; fin_cases i <;> simp
  have inv (s : ℝ) := phase_axial_translation_invariant hH hC hlo ha sa ell reg grad source invariant s
    (y := ![r,0]) hr
  simp only [points] at inv
  have eqf : (fun t : ℝ => ψ ![r,t]) = fun _ => ψ ![r,0] := funext fun t => (inv t).1
  have line : HasDerivAt (fun t : ℝ => (![r,t] : P)) (basisVector 1) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [basisVector] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  have nh : {y : P | 0 < y 0} ∈ 𝓝 (![r,z] : P) :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hr
  have d := (((reg.contDiffAt nh).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z line).deriv
  change deriv (fun t : ℝ => ψ ![r,t]) z = _ at d
  rw [eqf,deriv_const] at d
  refine ⟨d.symm,?_⟩
  have flat (s : ℝ) : quotientFlux A ψ 0 ![r,s] = quotientFlux A ψ 0 ![r,0] := by
    have am := invariant s ![r,0] hr
    rw [points] at am
    simp only [quotientFlux,am,(inv s).2]
  have law := axial_flux_height_independent hH hC ha reg (fun y hy i j => (sa y hy i j).2)
    grad source hr flat
  change r^2*quotientFlux A ψ 0 ![r,z] = _
  rw [flat]
  linear_combination r * law

end
end Ericksen.Plane.RadialLift
