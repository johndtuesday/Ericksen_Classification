import Ericksen.PrincipalSpectrumReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The two remaining eigenvalues, after removing the measured normal
root, are selected in increasing order. The tuple is ordered only in
its two tangential slots. -/
def normalFirstSpectrum (S D : ℝ → ℝ) (t : ℝ) : V :=
  let h := S t-D t
  let k := Real.sqrt (h^2-4/(D t))
  ![D t,(h-k)/2,(h+k)/2]

/-- The ordered quadratic formula applied to the other two principal
roots. Its radicand is exactly their squared gap. -/
theorem tangential_root_readings {s a b e : ℝ} (sum : s=a+b+e) (prod : a*b*e=1) (ord : b≤e) :
    (s-a)^2-4/a=(e-b)^2 ∧ ((s-a)-Real.sqrt ((s-a)^2-4/a))/2=b ∧
      ((s-a)+Real.sqrt ((s-a)^2-4/a))/2=e := by
  have nz : a≠0 := by intro h; simp [h] at prod
  have inv : 4/a=4*b*e := (div_eq_iff nz).mpr (by linear_combination -4*prod)
  have rad : (s-a)^2-4/a=(e-b)^2 := by rw [sum,inv]; ring
  refine ⟨rad,?_⟩; rw [rad,Real.sqrt_sq (sub_nonneg.mpr ord),sum]; constructor <;> ring

/-- On a physical unit-volume germ with a regular principal invariant,
the ordered three profiles are the spectrum of the actual Cartesian
tensor. At a simple-spectrum point their scalar formulas are smooth. -/
theorem normal_first_spectral_data {c : Chart} {z : V} (hz : z∈c.target) {u : V → ℝ}
    {S D : ℝ → ℝ} (su : ContDiffAt ℝ ∞ u z) (ss : ContDiffAt ℝ ∞ S (u z))
    (sd : ContDiffAt ℝ ∞ D (u z)) (reg : invariantGradient u z≠0)
    (law : ∀ᶠ y in 𝓝 z,(spatialB c y).det=1 ∧ tracePair (spatialB c y) 0=S (u y) ∧
      (spatialB c y).mulVec (invariantGradient u y)=D (u y) • invariantGradient u y) :
    let d := normalFirstSpectrum S D
    (∀ᶠ y in 𝓝 z, ∃ Q : Mat, Q.transpose*Q=1 ∧ BlockStress.conjugate Q (spatialB c y)=diagonal (d (u y))) ∧
    (strainDiscriminant (tracePair (spatialB c z) 0) (tracePair (spatialB c z) 1)≠0 →
      (∀ i, ContDiffAt ℝ ∞ (fun t => d t i) (u z)) ∧ Function.Injective (d (u z))) := by
  intro d
  have cg : ContinuousAt (invariantGradient u) z := (contDiffAt_pi.mpr (fun i => pd_smooth su i)).continuousAt
  have data : ∀ᶠ y in 𝓝 z, ∃ (Q : Mat) (b e : ℝ), b≤e ∧ Q.transpose*Q=1 ∧
      BlockStress.conjugate Q (spatialB c y)=diagonal ![D (u y),b,e] ∧
      (S (u y)-D (u y))^2-4/D (u y)=(e-b)^2 ∧ d (u y)=![D (u y),b,e] := by
    filter_upwards [law,cg.eventually_ne reg] with y h ny
    obtain ⟨Q,b,e,ord,ort,diag⟩ := ordered_normal_principal_frame
      (show (spatialB c y).transpose=spatialB c y by simp [spatialB,transpose_mul]) ny h.2.2
    obtain ⟨vol,s,_⟩ := diagonal_spectral_readings ort diag
    change (spatialB c y).det = D (u y)*b*e at vol
    change tracePair (spatialB c y) 0 = D (u y)+b+e at s
    obtain ⟨rad,low,high⟩ := tangential_root_readings (h.2.1.symm.trans s) (vol.symm.trans h.1) ord
    refine ⟨Q,b,e,ord,ort,diag,rad,?_⟩
    ext i; fin_cases i <;> first | rfl | exact low | exact high
  refine ⟨data.mono (fun y ⟨Q,b,e,_,oq,h,_,eq⟩ => ⟨Q,oq,eq.symm ▸ h⟩),?_⟩
  intro disc
  obtain ⟨Q,b,e,_,oq,h,rad,eq⟩ := data.self_of_nhds
  obtain ⟨v,s,t⟩ := diagonal_spectral_readings oq h
  have prod : D (u z)*b*e=1 := v.symm.trans law.self_of_nhds.1
  change tracePair (spatialB c z) 0 = D (u z)+b+e at s
  change tracePair (spatialB c z) 1 = D (u z)*b+D (u z)*e+b*e at t
  rw [s,t,strain_discriminant_gaps prod] at disc
  have gaps : D (u z)≠b ∧ D (u z)≠e ∧ b≠e := by
    refine ⟨fun he => disc (by rw [he];ring),fun he => disc (by rw [he];ring),fun he => disc (by rw [he];ring)⟩
  have nz : D (u z)≠0 := (physical_principal_value_positive hz reg law.self_of_nhds.2.2).ne'
  have root := (((ss.sub sd).pow 2).sub (contDiffAt_const.div sd nz)).sqrt
    (show (S (u z)-D (u z))^2-4/D (u z)≠0 by rw [rad]; exact pow_ne_zero _ (sub_ne_zero.mpr gaps.2.2.symm))
  constructor
  · intro i; fin_cases i
    · exact sd
    · exact ((ss.sub sd).sub root).div_const _
    · exact ((ss.sub sd).add root).div_const _
  rw [eq]
  intro i k same; fin_cases i <;> fin_cases k <;> simp_all [Matrix.cons_val_two]

end
end Ericksen.Variable
