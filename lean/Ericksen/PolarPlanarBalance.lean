import Ericksen.PolarHorizontalLine

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes Compatibility

/-- The Cartesian differential operator ∂x − i∂y, with the physical xy-plane fixed. -/
def poleHorizontalD (F : V → ℂ) (x : V) : ℂ :=
  fderiv ℝ F x (basisVector 0) - Complex.I * fderiv ℝ F x (basisVector 1)

/-- The horizontal components of the actual three-dimensional stress divergence. -/
def planarForce (T : V → Mat) (x : V) : ℂ :=
  ⟨divergence T x 0, divergence T x 1⟩

/-- The real and imaginary readings of the complex derivative are planar
divergence and scalar curl, respectively. -/
theorem pole_horizontal_readings {F : V → ℂ} {x : V} (reg : DifferentiableAt ℝ F x) :
    (poleHorizontalD F x).re = partialD 0 (fun y => (F y).re) x + partialD 1 (fun y => (F y).im) x ∧
    (poleHorizontalD F x).im = partialD 0 (fun y => (F y).im) x - partialD 1 (fun y => (F y).re) x := by
  have hr (i) : partialD i (fun y => (F y).re) x = (fderiv ℝ F x (basisVector i)).re :=
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x reg.hasFDerivAt).fderiv _
  have hi (i) : partialD i (fun y => (F y).im) x = (fderiv ℝ F x (basisVector i)).im :=
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x reg.hasFDerivAt).fderiv _
  simp [poleHorizontalD,hr,hi,Complex.mul_re,Complex.mul_im]

/-- Two derivatives of each stress entry suffice for the differentiability
of every row of its physical divergence. -/
theorem polar_row_regular {T : V → Mat} {x : V}
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun y => T y a b) x) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y => divergence T y i) x :=
  ContDiffAt.sum fun j _ => ((reg i j).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const

/-- A differentiable local pressure balancing a C² stress has symmetric
mixed force derivatives, without any global choice of pressure. -/
theorem polar_balanced_force_closed {T : V → Mat} {p : V → ℝ} {x : V}
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun y => T y a b) x) (bal : pressureBalances T p x) (i j : Fin 3) :
    partialD i (fun y => divergence T y j) x = partialD j (fun y => divergence T y i) x := by
  have pr := (pressure_iff_primitive _ _ _).mp bal
  have hp : ContDiffAt ℝ 2 p x := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,pr,fun _ h => h⟩,ContDiffAt.sum fun a _ => (polar_row_regular reg a).smul contDiffAt_const⟩
  have eq (s t : Fin 3) : partialD s (fun y => divergence T y t) x = partialD s (partialD t p) x := by
    have h : (fun y => divergence T y t) =ᶠ[𝓝 x] partialD t p := bal.mono fun _ b => b.2 t
    exact DFunLike.congr_fun h.fderiv_eq _
  rw [eq,eq]
  simpa [partialD,along,bracket,sub_eq_zero] using commutes_on_scalar (fun _ => basisVector i)
    (fun _ => basisVector j) p x hp (differentiableAt_const _) (differentiableAt_const _)

/-- The complex horizontal derivative of the force has zero imaginary
part. Its real part is the full pressure source minus the axial divergence. -/
theorem planar_force_pressure_identity {T : V → Mat} {p : V → ℝ} {x : V}
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun y => T y a b) x) (bal : pressureBalances T p x) :
    poleHorizontalD (planarForce T) x =
      (vectorDiv (divergence T) x - partialD 2 (fun y => divergence T y 2) x : ℝ) := by
  have df : DifferentiableAt ℝ (planarForce T) x := by
    change DifferentiableAt ℝ (fun y => Complex.mk _ _) x
    have h (i) := (polar_row_regular reg i).differentiableAt le_rfl
    exact Complex.equivRealProdCLM.symm.differentiableAt.comp x ((h 0).prodMk (h 1))
  have eq := pole_horizontal_readings df
  apply Complex.ext
  · rw [eq.1]; simp [planarForce,vectorDiv,Fin.sum_univ_three]
  · rw [eq.2]; change partialD 0 (fun y => divergence T y 1) x - partialD 1 (fun y => divergence T y 0) x = 0
    exact sub_eq_zero.mpr (polar_balanced_force_closed reg bal 0 1)

end
end Ericksen.Plane.Dilation
