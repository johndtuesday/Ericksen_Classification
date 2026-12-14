import Ericksen.PhysicalMarkedTrace

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Cartesian Matrix
noncomputable section

/-- Projection from the three source polar parameters to physical radius
and height. The middle (angle) coordinate drops out. -/
def radiusHeight : V →L[ℝ] P := ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 2]

private theorem radiusHeight_eq (q : V) : radiusHeight q = ![q 0,q 2] := by ext i; fin_cases i <;> rfl

private theorem projection_basis :
    radiusHeight (basisVector 0) = basisVector 0 ∧ radiusHeight (basisVector 1) = 0 ∧
      radiusHeight (basisVector 2) = basisVector 1 := by
  constructor
  · ext j; fin_cases j <;> rfl
  constructor <;> ext j <;> fin_cases j <;> rfl

/-- Columns of the true three-parameter quotient placement derivative.
The displayed rotation is in the target. -/
theorem quotient_placement_jac {R Z ψ : P → ℝ} {q : V} (κ u : ℝ)
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (dψ : DifferentiableAt ℝ ψ (radiusHeight q)) :
    let y := radiusHeight q
    jac (quotientPlacement R Z ψ κ u) q = F3.rotation (κ*q 1+u*ψ y) *
      !![partial₂ 0 R y,0,partial₂ 1 R y; R y*(u*partial₂ 0 ψ y),R y*κ,R y*(u*partial₂ 1 ψ y);
        partial₂ 0 Z y,0,partial₂ 1 Z y] := by
  let pr := (ContinuousLinearMap.proj (1 : Fin 3) : V →L[ℝ] ℝ)
  have rad := dR.hasFDerivAt.comp q radiusHeight.hasFDerivAt
  have height := dZ.hasFDerivAt.comp q radiusHeight.hasFDerivAt
  have angle := ((pr.hasFDerivAt (x := q)).const_mul κ).add ((dψ.hasFDerivAt.comp q radiusHeight.hasFDerivAt).const_mul u)
  change jac (fun t => cyl (R ![t 0,t 2]) (κ*t 1+u*ψ ![t 0,t 2]) (Z ![t 0,t 2])) q = _
  simp only [← radiusHeight_eq]
  refine (F3.cylJac _ _ _ q rad angle height).trans ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ContinuousLinearMap.comp_apply,projection_basis.1,projection_basis.2.1,projection_basis.2.2,pr,basisVector,partial₂]

/-- Signed Cartesian volume density in the polar parameters, before
dividing by the source volume density r. -/
def areaReading (R Z : P → ℝ) (κ : ℝ) (y : P) : ℝ :=
  κ*R y*(partial₂ 0 R y*partial₂ 1 Z y - partial₂ 1 R y*partial₂ 0 Z y)

/-- First invariant expressed in physical quotient coordinates. -/
def traceReading (R Z ψ : P → ℝ) (κ u : ℝ) (y : P) : ℝ :=
  (partial₂ 0 R y)^2+(partial₂ 1 R y)^2+(R y*κ/y 0)^2+
    (R y*u)^2*((partial₂ 0 ψ y)^2+(partial₂ 1 ψ y)^2)+(partial₂ 0 Z y)^2+(partial₂ 1 Z y)^2

theorem quotient_volume_reading {R Z ψ : P → ℝ} {q : V} (κ u : ℝ)
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (dψ : DifferentiableAt ℝ ψ (radiusHeight q)) :
    (jac (quotientPlacement R Z ψ κ u) q).det = areaReading R Z κ (radiusHeight q) := by
  rw [quotient_placement_jac κ u dR dZ dψ,det_mul,F3.rotation_det,one_mul]
  simp [areaReading,det_fin_three]
  ring

theorem quotient_trace_reading {R Z ψ : P → ℝ} {q : V} (κ u : ℝ)
    (dR : DifferentiableAt ℝ R (radiusHeight q)) (dZ : DifferentiableAt ℝ Z (radiusHeight q))
    (dψ : DifferentiableAt ℝ ψ (radiusHeight q)) :
    (cylindricalGram (quotientPlacement R Z ψ κ u) q).trace = traceReading R Z ψ κ u (radiusHeight q) := by
  dsimp only [cylindricalGram]
  rw [quotient_placement_jac κ u dR dZ dψ,Matrix.mul_assoc,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  change _ = (partial₂ 0 R _)^2+(partial₂ 1 R _)^2+(_*κ/q 0)^2+(_*u)^2*
    ((partial₂ 0 ψ _)^2+(partial₂ 1 ψ _)^2)+(partial₂ 0 Z _)^2+(partial₂ 1 Z _)^2
  simp [Matrix.trace,Matrix.diag,mul_apply,F3.scaleColumns,Fin.sum_univ_three,div_eq_mul_inv]
  ring

/-- The signed source volume r follows from the original local unit
determinant and polar agreement with the actual chart. -/
theorem polar_volume_of_isochoric_germ {c : Chart} {q : V} {F : V → V}
    (iso : isochoric c) (mark : F3.source q = c.base.coords)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] F) : ∀ᶠ t in 𝓝 q,(jac F t).det=t 0 := by
  obtain ⟨N,op,base,sub,vol⟩ := iso
  have mem : ∀ᶠ t in 𝓝 q,F3.source t ∈ N :=
    (F3.source_smooth q).continuousAt.eventually (by rw [mark]; exact op.mem_nhds base)
  filter_upwards [mem,agree.eventuallyEq_nhds] with p hp eq
  have df : DifferentiableAt ℝ (placed c) (F3.source p) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds (sub hp))).differentiableAt (by simp)
  have dj : jac F p = jac (placed c ∘ F3.source) p := by
    ext i j
    exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) eq.symm.fderiv_eq
  have det : (jac (placed c) (F3.source p)).det=1 := vol _ hp
  rw [dj,jac_comp _ _ _ df ((F3.source_smooth p).differentiableAt le_rfl),det_mul,det,F3.source_jac,
    det_mul,F3.rotation_det]
  simp [F3.scaleColumns,det_fin_three]

end
end Ericksen.Plane.Meridian
