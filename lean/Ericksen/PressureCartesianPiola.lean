import Ericksen.PressureOrbitCoefficient
import Ericksen.SimilarityMeridianMark
import Ericksen.RelatedFieldBracket

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- Euclidean gradient of squared orbit speed for the target generator. -/
def pressureSpeedGradient (t : Generator 0) (y : V) : V := (-2:ℝ) • t.rotation (t.field y)

/-- The differential of squared speed is the scalar product with the
actual Euclidean gradient, for every testing direction. -/
theorem pressure_speed_gradient_pair (t : Generator 0) (y w : V) :
    fderiv ℝ (speedSq t) y w=dot (pressureSpeedGradient t y) w := by
  rw [squared_speed_differential]
  have h := t.skew (t.field y) w
  change _=dotProduct ((-2:ℝ) • _) _
  rw [smul_dotProduct]; change _=(-2:ℝ)*dot (t.rotation (t.field y)) w
  linear_combination 2*h

/-- The gradient of squared orbit speed has constant derivative minus twice
the square of the skew rotation operator. -/
theorem pressure_speed_gradient_derivative (t : Generator 0) (y : V) :
    HasFDerivAt (pressureSpeedGradient t) ((-2:ℝ) • t.rotation.comp t.rotation) y := by
  have dt : HasFDerivAt t.field t.rotation y := by simpa [Generator.field] using t.rotation.hasFDerivAt.add_const t.translation
  exact (t.rotation.hasFDerivAt.comp y dt).const_smul (-2:ℝ)

/-- The Euclidean Laplacian of the squared speed of a three-dimensional
rotation is four times the squared angular speed. -/
theorem pressure_target_speed_divergence (t : Generator 0) (y : V) :
    vectorDiv (pressureSpeedGradient t) y=4*dot t.spin t.spin := by
  let h := pressure_speed_gradient_derivative t y
  have entry (i : Fin 3) : partialD i (fun z => pressureSpeedGradient t z i) y=
      (-2:ℝ)*(t.rotation (t.rotation (basisVector i))) i := DFunLike.congr_fun (hasFDerivAt_pi'.mp h i).fderiv _
  simp only [vectorDiv,entry,t.rotation_eq_cross,dot,dotProduct,Fin.sum_univ_three]
  simp [crossProduct,basisVector]; ring

/-- In an isochoric physical chart the material Piola current pushes forward
to the actual Euclidean speed gradient throughout a neighborhood. -/
theorem pressure_piola_related (c : Chart) (iso : isochoric c) (t : Generator 0) :
    ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (piolaFlux (placed c) (pressureSpeedGradient t) x)=
      pressureSpeedGradient t (placed c x) := by
  obtain ⟨N,on,hx,_,vol⟩ := iso
  filter_upwards [c.openSource.mem_nhds c.hasBase,on.mem_nhds hx] with x src hn
  have df : DifferentiableAt ℝ (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds src)).differentiableAt (by simp)
  rw [←mat_action,piolaFlux,chartJac_eq df,mulVec_mulVec,mul_adjugate,show (jac (placed c) x).det=1 from vol x hn,one_smul,one_mulVec]

/-- The physical speed current is differentiable on the material chart. -/
theorem pressure_piola_differentiable (c : Chart) (t : Generator 0) {x : V} (hx : x∈c.source) :
    DifferentiableAt ℝ (piolaFlux (placed c) (pressureSpeedGradient t)) x := by
  have sm : ContDiffAt ℝ 2 (placed c) x := (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun z => ∑ j : Fin 3,(chartJac (placed c) z).adjugate i j*pressureSpeedGradient t (placed c z) j) x
  exact DifferentiableAt.sum (fun j _ => (cofactor_entry_diff sm i j).mul
    ((differentiableAt_pi.mp (pressure_speed_gradient_derivative t _).differentiableAt j).comp x (sm.differentiableAt (by norm_num))))

/-- In material Cartesian coordinates the squared-speed Piola current has
constant divergence at an isochoric chart mark. -/
theorem pressure_material_speed_divergence (c : Chart) (iso : isochoric c) (t : Generator 0) :
    vectorDiv (piolaFlux (placed c) (pressureSpeedGradient t)) c.base.coords=4*dot t.spin t.spin := by
  obtain ⟨_,_,hx,_,vol⟩ := iso
  have sm : ContDiffAt ℝ 2 (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  rw [piola_divergence sm (pressure_speed_gradient_derivative t _).differentiableAt,
    chartJac_eq (sm.differentiableAt (by norm_num)),show (jac (placed c) c.base.coords).det=1 from vol _ hx,
    one_mul,pressure_target_speed_divergence]

/-- The squared-speed Piola current commutes with the matched material
rotation. This gives the angular contribution to its cylindrical divergence. -/
theorem pressure_piola_angular_derivative {d : V} (f : BasedFrame d) (s t : Generator 0) (push : forwardMatch f s t) :
    let x := f.chart.base.coords
    let U := piolaFlux (placed f.chart) (pressureSpeedGradient t)
    fderiv ℝ U x (s.field x)=s.rotation (U x) := by
  intro x U
  have rot (g : Generator 0) (q : V) : HasFDerivAt g.field g.rotation q := by
    simpa [Generator.field] using g.rotation.hasFDerivAt.add_const g.translation
  have sm : ContDiffAt ℝ 2 (placed f.chart) x := (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  have h := bracket_of_related_fields _ s.field U t.field (pressureSpeedGradient t) x sm (rot s x).differentiableAt
    (pressure_piola_differentiable _ _ f.chart.hasBase) (rot t _).differentiableAt (pressure_speed_gradient_derivative t _).differentiableAt
    push (pressure_piola_related _ f.inc.1 t)
  rw [(pressure_speed_gradient_derivative t _).fderiv,(rot s x).fderiv,(rot t _).fderiv] at h
  have zero : fderiv ℝ (placed f.chart) x (fderiv ℝ U x (s.field x)-s.rotation (U x))=0 := by
    rw [←h]; simp [pressureSpeedGradient]
  apply sub_eq_zero.mp
  exact placed_derivative_injective _ f.chart.hasBase (zero.trans (map_zero _).symm)

end
end Ericksen.Plane.CylinderModes
