import Ericksen.PhysicalCyclicCoframe
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The orientation-preserving cyclic permutation of the three principal columns. -/
def cycleLeafAxes (A : Mat) : Mat := Matrix.of fun i j=>A i (Spectrum.nextIndex j)

/-- Rotating the three labels preserves orientation, orthonormality, and
the complete diagonalized strain, in the correspondingly rotated spectrum. -/
theorem cycle_leaf_axis_data (A : Mat) (d : V) (proper : A.det=1) (ort : A.transpose*A=1) :
    (cycleLeafAxes A).det=1 ∧ (cycleLeafAxes A).transpose*cycleLeafAxes A=1 ∧
    BlockStress.conjugate (cycleLeafAxes A) (diagonal (d ∘ Spectrum.nextIndex))=BlockStress.conjugate A (diagonal d) := by
  have perm (i : Fin 3) : Spectrum.lastIndex (Spectrum.nextIndex i)=i := by fin_cases i <;> rfl
  have inj : Function.Injective Spectrum.nextIndex := fun i j e=>(perm i).symm.trans ((congrArg Spectrum.lastIndex e).trans (perm j))
  constructor
  · rw [←proper,det_fin_three,det_fin_three];change
      A 0 1*A 1 2*A 2 0-A 0 1*A 1 0*A 2 2-A 0 2*A 1 1*A 2 0+A 0 2*A 1 0*A 2 1+A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1=_
    ring
  constructor
  · ext i j
    simpa [mul_apply,cycleLeafAxes,one_apply,inj.eq_iff] using congrArg (fun M : Mat=>M (Spectrum.nextIndex i) (Spectrum.nextIndex j)) ort
  ext i j
  simp [BlockStress.conjugate,mul_apply,mul_diagonal,cycleLeafAxes,Fin.sum_univ_three,Spectrum.nextIndex,Function.comp_apply]
  ring

/-- Reindex a based physical frame without changing its physical chart. -/
def cycleLeafFrame {d : V} (f : BasedFrame d) : BasedFrame (d ∘ Spectrum.nextIndex) where
  chart:=f.chart
  inc:=f.inc
  axes:=cycleLeafAxes ∘ f.axes
  frame:=by
    filter_upwards [f.frame] with y h
    obtain ⟨p,o,s⟩:=cycle_leaf_axis_data (f.axes y) d h.1 h.2.1
    exact ⟨p,o,h.2.2.1.trans s.symm,fun i j=>h.2.2.2 i (Spectrum.nextIndex j)⟩

/-- The signed Frobenius readings themselves are cyclically relabeled. -/
theorem cycle_leaf_twist {d : V} (f : BasedFrame d) (i : Fin 3) :
    principalTwist (cycleLeafFrame f).axes i=principalTwist f.axes (Spectrum.nextIndex i) := by
  have col (j : Fin 3) : principalColumn (cycleLeafFrame f).axes j=principalColumn f.axes (Spectrum.nextIndex j) := by
    funext y k;rw [principalColumn_apply,principalColumn_apply];rfl
  funext y;unfold principalTwist;rw [col,col,col];fin_cases i <;> rfl

/-- The archive uses the signed bracket reading for counting twists. Its
zero set agrees locally with that of the Cartesian director helicity. -/
theorem physical_leaf_twist_zero_iff {d : V} (f : BasedFrame d) :
    ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0 ↔ directorHelicity (principalColumn f.axes i) y=0 := by
  filter_upwards [eventually_eventually_nhds.mpr f.frame,f.frame] with y loc h
  let D:=fun i=>principalColumn f.axes i y
  have der (i) : DifferentiableAt ℝ (principalColumn f.axes i) y :=
    differentiableAt_pi.mpr fun j=>by simpa only [principalColumn_apply] using (h.2.2.2 j i).differentiableAt (by decide)
  have one : signedRulerVolume D=1 := by
    rw [←h.1,det_fin_three];simp [D,signedRulerVolume,dotProduct,Fin.sum_univ_three,cross_apply,principalColumn_apply];ring
  intro i
  rw [principal_twist_helicity (loc.mono fun _ k=>k.2.1) der]
  change -(signedRulerVolume D*_)=0 ↔ _
  simp [one]
end
end Ericksen.OneTwist
