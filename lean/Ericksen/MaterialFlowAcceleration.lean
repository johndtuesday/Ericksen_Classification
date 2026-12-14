import Ericksen.MaterialSectionHessian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The physical acceleration of a based material flow lift consists of
its finite chart matrix times the label and time acceleration, the true
section Hessian, and two velocity terms multiplied by the zoom. -/
theorem material_flow_acceleration (S : OrbitSection) (Y : Generator 1) (p : V) (cen : Y.field p=0)
    (x : P) (zero : S.position x=0) (nz : S.scale≠0) (sm : ContDiffAt ℝ 2 S.position x)
    (X h : ℝ → V) (based : h 0=sliceMap x) (reg : ContDiffAt ℝ 2 h 0)
    (agree : properSectionFlow S Y p ∘ h =ᶠ[𝓝 0] X) :
    let w:=deriv h 0;let b:=orbitProjection w;let j:=fderiv ℝ S.position x b
    deriv (deriv X) 0=((properOrbitReading Y S x).axes x).mulVec (deriv (deriv h) 0)+
      fderiv ℝ (fderiv ℝ S.position) x b b+
      w 2 • (S.scale • properIncrement Y j)+w 2 • (S.scale • properIncrement Y (deriv X 0)) := by
  let γ:=orbitProjection ∘ h
  let τ:V →L[ℝ] ℝ:=ContinuousLinearMap.proj 2
  have lab : γ 0=x:=by simp [γ,based,labels_slice]
  have ti : (τ ∘ h) 0=0:=by change h 0 2=0;rw [based,time_slice]
  have sg : ContDiffAt ℝ 2 γ 0:=orbitProjection.contDiff.contDiffAt.comp 0 reg
  have sj:=curve_chain_jets S.position γ (lab.symm ▸ sm) sg
  have gj:=material_linear_curve_jets orbitProjection h reg
  have tj:=material_linear_curve_jets τ h reg
  have row:=proper_based_curve_jets Y p S.origin S.scale nz cen (S.position ∘ γ) (τ ∘ h)
    (by simp [lab,zero]) ti ((lab.symm ▸ sm).comp 0 sg) (τ.contDiff.contDiffAt.comp 0 reg)
  change deriv (properSectionFlow S Y p ∘ h) 0=_ ∧ deriv (deriv (properSectionFlow S Y p ∘ h)) 0=_ at row
  rw [agree.deriv_eq,agree.deriv.deriv_eq] at row
  dsimp only
  rw [row.2,←row.1,sj.1,sj.2,lab,show deriv γ 0=_ from gj.1,show deriv (deriv γ) 0=_ from gj.2,tj.1,tj.2,material_basis_action S Y x zero]
  change _=_
  abel

end
end Ericksen.Plane.Dilation
