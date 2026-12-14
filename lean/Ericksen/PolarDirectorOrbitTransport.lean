import Ericksen.PolarDirectorHessian

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The signed material director differentiates along the common similarity
as the action of the constant source spin. Its radial dilation contributes no
term to the derivative of a unit vector. -/
theorem pole_signed_orbit_derivative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (o q : V) (cy : Y.field o=0) (cd : D.field q=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (i : Fin 3) :
    let x := f.chart.base.coords
    fderiv ℝ (poleDirector f i) x (Y.field x) = Y.rotation (poleDirector f i x) := by
  intro x
  let u := poleDirector f i x
  have unit : dotProduct u u = 1 := by simpa only [if_pos rfl] using (pole_director_germ pos inj f).self_of_nhds.1 i i
  have skew : dotProduct (Y.rotation u) u = 0 := by
    rw [Y.rotation_eq_cross,dotProduct_comm,dot_cross_self]
  ext a
  have entry (b) := pole_projector_orbit_derivative pos inj f Y D o q cy cd law i a b
  dsimp only at entry
  calc
    _ = ∑ b,fderiv ℝ (fun z => materialProjectorStress d (placed f.chart) i z a b) x (Y.field x)*u b :=
      pole_director_derivative_recovery pos inj f i a (Y.field x)
    _ = ∑ b,(Y.rotation u a*u b+u a*Y.rotation u b)*u b :=
      Finset.sum_congr rfl fun b _ => congrArg (fun z => z*u b) (entry b)
    _ = _ := by
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
      change Y.rotation u a * dotProduct u u + u a * dotProduct (Y.rotation u) u = _
      rw [unit,skew]; ring

/-- The signed spin law holds for the entire physical chart germ and hence
can be differentiated in the original Cartesian coordinates. -/
theorem pole_signed_orbit_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (Y D : Generator 1) (o q : V) (cy : Y.field o=0) (cd : D.field q=0)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x))
    (i : Fin 3) : ∀ᶠ y in 𝓝 f.chart.base.coords,
      fderiv ℝ (poleDirector f i) y (Y.field y)=Y.rotation (poleDirector f i y) := by
  filter_upwards [based_meridian_rebase f,eventually_eventually_nhds.mpr law] with y rebase hy
  obtain ⟨mem,g,ch,axes⟩ := rebase
  have lawg : ∀ᶠ z in 𝓝 g.chart.base.coords, fderiv ℝ (placed g.chart) z (Y.field z)=D.field (placed g.chart z) := by
    simpa only [ch] using hy
  have same : poleDirector g i = poleDirector f i := by funext z; simp only [poleDirector,materialColumns,ch,axes]; rfl
  simpa only [same,ch] using pole_signed_orbit_derivative pos inj g Y D o q cy cd lawg i

/-- In the posed Cartesian chart the source rotation maps horizontal components
to horizontal components and annihilates the axial component. -/
theorem pole_posed_director_spin {c : MaterialCircleBand} {U : Mat} {ω : ℝ}
    (ort : U.transpose*U=1) (det : U.det=1) (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (cen : c.material.field 0=0) (u : V) :
    (polarRulerGenerator c.material U).rotation u = ![-ω*u 1,ω*u 0,0] := by
  let Y := polarRulerGenerator c.material U
  have zero : Y.field 0=0 := by rw [pole_posed_velocity _ _ ort det _ spin cen]; ext a; fin_cases a <;> simp
  have tr : Y.translation=0 := by simpa [Generator.field] using zero
  have vel := pole_posed_velocity _ _ ort det _ spin cen u
  change Y.field u=_ at vel
  rw [Generator.field,tr,add_zero,one_smul] at vel
  ext a
  have h := congrFun vel a
  fin_cases a <;> simp_all [Pi.add_apply] <;> linarith

end
end Ericksen.Plane.Dilation
