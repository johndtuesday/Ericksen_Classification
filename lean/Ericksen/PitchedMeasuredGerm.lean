import Ericksen.PitchedActualLocus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- The 22 readings as functions of the actual local placement, its signed
principal frame, and the two given generators. No choice of nearby frames
and no ODE solution enters this definition. -/
def measuredScrewGerm {d : V} (f : BasedFrame d) (s t : Generator 0) (y q : P) :
    AugmentedIndex ⊕ Fin 2 → ℝ :=
  let X := placedMeridianSlice f s y
  Sum.elim (realAugmentedPoint (rotationReading (chartMeridianState f ∘ X) (chartMeridianVelocity f t ∘ X) q))
    (fun i=>screwPitchPair s t i/q 0)

/-- At the base of the measured meridian the physical readings give precisely
the enlarged normalized state at the original marked frame. -/
theorem measured_screw_germ_mark {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P) :
    measuredScrewGerm f s t y y=screwStateMark f s t (y 0) := by
  simp only [measuredScrewGerm,screwStateMark,rotationReading,Function.comp_apply,
    placed_meridian_slice_mark,realAugmentedPoint,normMark]
  rfl

/-- The concrete germ of a physical matched pair is C² and differentiates to
the two explicit autonomous fields at the specified positive radius. -/
theorem measured_screw_germ_jets {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (pr : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    let Y := measuredScrewGerm f s t y
    ContDiffAt ℝ 2 Y y ∧ ∀ i,fderiv ℝ Y y (meridianInputField i y)=
      screwStateField d (dot s.spin s.spin) i (Y y) := by
  intro Y
  obtain ⟨g,u,_,agree,reg,laws⟩ := local_physical_meridian_pushforwards f s t y pr pos inj push
  let X := realAugmentedPoint ∘ rotationReading (fun q=>(g q).state) u
  let X' := fun q : P=>Sum.elim (X q) (fun i=>screwPitchPair s t i/q 0)
  have h := screw_extend_meridian_jets d (dot s.spin s.spin) (screwPitchPair s t) X pr reg laws
  have same : X' =ᶠ[𝓝 y] Y := (agree.1.and agree.2).mono fun q data => by
    simp only [X',X,Y,measuredScrewGerm,Function.comp_apply,rotationReading,data.1,data.2]
  refine ⟨h.1.congr_of_eventuallyEq same.symm,fun i=>?_⟩
  rw [←same.fderiv_eq,←same.self_of_nhds]
  exact h.2 i

/-- Geometric coherence on a complete exterior source meridian. Every pair
(radius, axial label) past one cutoff has a genuine matching physical germ
with that radius, the specified angular rates and pressure slopes, and the
same 22 readings on an open parameter neighborhood. -/
def coherentScrewBand (d : V) (G H k l : ℝ) (z : ℝ → ℝ → AugmentedIndex ⊕ Fin 2 → ℝ) : Prop :=
  ∀ᶠ r in atTop,∀ j : ℝ,∃ (f : BasedFrame d) (s t : Generator 0) (c : V),
    0<r ∧ s.spin≠0 ∧ t.spin≠0 ∧ dot s.spin s.spin=G ∧ dot t.spin t.spin=H ∧
    s.rotation (s.field c)=0 ∧ orbitRadiusSq s c f.chart.base.coords=r^2 ∧ forwardMatch f s t ∧
    forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l ∧
    (fun q : P=>z (q 1) (q 0)) =ᶠ[𝓝 (![r,j]:P)] measuredScrewGerm f s t ![r,j]

/-- Coherence of the measured germs supplies actual-locus membership and
both exterior ODEs, uniformly in the cutoff for every real axial label. -/
theorem coherent_screw_band_equations {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {z} (coh : coherentScrewBand d G H k l z) :
    (∀ᶠ r in atTop,∀ j : ℝ,z j r∈screwLocus d G H k l) ∧
    (∀ᶠ r in atTop,∀ j : ℝ,HasDerivAt (z j) (r⁻¹ • screwStateField d G 0 (z j r)) r) ∧
    axialBandEquation univ z (screwStateField d G 1) := by
  have all : ∀ᶠ r in atTop,∀ j : ℝ,z j r∈screwLocus d G H k l ∧
      HasDerivAt (z j) (r⁻¹ • screwStateField d G 0 (z j r)) r ∧
      HasDerivAt (fun a=>z a r) (r⁻¹ • screwStateField d G 1 (z j r)) j := coh.mono fun r hr j=>by
    obtain ⟨f,s,t,c,pr,ss,ts,sg,tg,axis,rad,pm,fs,bs,same⟩ := hr j
    let y : P := ![r,j]
    let Z := fun a : P=>z (a 1) (a 0)
    have eq : Z =ᶠ[𝓝 y] measuredScrewGerm f s t y := same
    have mark : z j r=screwStateMark f s t r := eq.self_of_nhds.trans (measured_screw_germ_mark f s t y)
    have data := measured_screw_germ_jets f s t y pr pos inj pm
    have sm : DifferentiableAt ℝ Z y := (data.1.congr_of_eventuallyEq eq).differentiableAt (by decide)
    have dir (i : Fin 2) : fderiv ℝ Z y (chartBasis i)=r⁻¹ • screwStateField d G i (z j r) := by
      have e := data.2 i
      rw [←eq.self_of_nhds,←eq.fderiv_eq,sg] at e
      change fderiv ℝ Z y (r • chartBasis i)=_ at e
      change fderiv ℝ Z y (chartBasis i)=r⁻¹ • screwStateField d G i (Z y)
      rw [←e,map_smul,smul_smul,inv_mul_cancel₀ pr.ne',one_smul]
    have rv : HasDerivAt (fun a : ℝ=>(![a,j]:P)) (chartBasis 0) r := by
      apply hasDerivAt_pi.mpr; intro i; fin_cases i
      · simpa [chartBasis,Pi.basisFun_apply] using hasDerivAt_id' r
      · simpa [chartBasis,Pi.basisFun_apply] using hasDerivAt_const r j
    have zv : HasDerivAt (fun a : ℝ=>(![r,a]:P)) (chartBasis 1) j := by
      apply hasDerivAt_pi.mpr; intro i; fin_cases i
      · simpa [chartBasis,Pi.basisFun_apply] using hasDerivAt_const j r
      · simpa [chartBasis,Pi.basisFun_apply] using hasDerivAt_id' j
    have rd : HasDerivAt (z j) (r⁻¹ • screwStateField d G 0 (z j r)) r :=
      by
        rw [←dir 0]; exact (sm.hasFDerivAt : HasFDerivAt Z _ (![r,j]:P)).comp_hasDerivAt r rv
    have zd : HasDerivAt (fun a=>z a r) (r⁻¹ • screwStateField d G 1 (z j r)) j :=
      by
        rw [←dir 1]; exact (sm.hasFDerivAt : HasFDerivAt Z _ (![r,j]:P)).comp_hasDerivAt j zv
    exact And.intro (show z j r∈screwLocus d G H k l from ⟨f,s,t,c,r,pr,ss,ts,sg,tg,axis,rad,pm,fs,bs,mark⟩)
      (And.intro rd zd)
  exact ⟨all.mono fun r h j=>(h j).1,all.mono fun r h j=>(h j).2.1,
    all.mono fun r h j _=>(h j).2.2⟩

end
end Ericksen.Plane.CylinderModes
