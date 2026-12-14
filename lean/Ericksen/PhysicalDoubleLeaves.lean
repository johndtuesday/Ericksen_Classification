import Ericksen.UniaxialInverseRuler
import Ericksen.UniaxialShapeKernel
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A regular leaf label for the actual strain, its simple unit director and
projector pressure. The level tangent space is exactly the repeated eigenspace;
its shape operator has a unit null vector pointwise. -/
def doubleLeafGerm (A : V → Mat) (m s : ℝ) (z : V) : Prop :=
  ∃ (n : V → V) (p u : V → ℝ),ContDiffAt ℝ 3 n z ∧
    pressureBalances (fun y=>vecMulVec (n y) (n y)) p z ∧
    ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ (A y).mulVec (n y)=s • n y ∧
      ContDiffAt ℝ 2 u y ∧ HasFDerivAt u (pressureLeafForm n p y) y ∧
      fderiv ℝ u y (n y)=Real.exp (p y) ∧
      (∀ v : V,fderiv ℝ u y v=0 ↔ (A y).mulVec v=m • v) ∧
      ∃ v : V,dot v v=1 ∧ (A y).mulVec v=m • v ∧ fderiv ℝ n y v=0

/-- Transfer the uniaxial leaf theorem to a measured strain with a flat
development having possibly different positive constant squared lengths. -/
theorem double_leaf_from_development {A : V → Mat} {D : V → V} {z : V} {m s a b : ℝ} {p : V → ℝ}
    (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 D z)
    (sm : ∀ i j,ContDiffAt ℝ 3 (fun y=>A y i j) z)
    (spec : ∀ᶠ y in 𝓝 z,∃ U : Mat,U.transpose*U=1 ∧ A y=BlockStress.conjugate U (diagonal ![m,m,s]))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric D y=a • (1:Mat)+(b-a) • simpleLineProjector m s (A y))
    (bal : pressureBalances (fun y=>simpleLineProjector m s (A y)) p z) : doubleLeafGerm A m s z := by
  obtain ⟨n,sn,line⟩:=double_spectrum_director ds sm spec
  have bn:=pressure_of_stress_germ (line.mono fun _ h=>h.2.symm) bal
  have met:= (metric.and line).mono fun y ⟨g,h⟩=>g.trans (by rw [h.2])
  obtain ⟨pos,distinct,sf,scaled⟩:=normalize_double_gram pa pb ab reg met
  obtain ⟨u,L⟩:=uniaxial_regular_leaves pos distinct sn sf ((line.mono fun _ h=>h.1).and scaled) bn
  refine ⟨n,p,u,sn,bn,?_⟩
  filter_upwards [line,L] with y h lab
  have nn : n y≠0:=by intro e;have one:=h.1;rw [e] at one;simpa [dot] using one
  have per (v : V) : dot (n y) v=0 ↔ (A y).mulVec v=m • v := by
    rw [←projector_kernel_iff m s ds,h.2,line_dyad_action,smul_eq_zero];simp [nn]
  have eig : (A y).mulVec (n y)=s • n y := by
    conv_lhs => rw [reconstruct_line_strain m s ds (A y),h.2]
    rw [add_mulVec,smul_mulVec_assoc,smul_mulVec_assoc,one_mulVec,line_dyad_action,h.1,one_smul,←add_smul]
    rw [add_sub_cancel]
  obtain ⟨v,vv,perp,nul⟩:=lab.2.2.2.2
  exact ⟨h.1,eig,lab.1,lab.2.1,lab.2.2.1,fun v=>(lab.2.2.2.1 v).trans (per v),v,vv,(per v).mp perp,nul⟩

/-- Lemma C.1 on the original spatial chart. Pointwise positive double
spectrum and universal incompressible equilibrium supply the director, its
pressure, the normalized inverse development, and the regular leaves. -/
theorem physical_current_double_leaves (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧
      spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    doubleLeafGerm (spatialB c) m s (placed c c.base.coords) := by
  have hy:=c.mapsTo _ c.hasBase
  have reg : ContDiffAt ℝ ∞ (inverseCoord c) (placed c c.base.coords):=c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have met:=inverse_gram_strain_germ c inc.1
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).1
  apply double_leaf_from_development ds (mul_pos pm ps) (sq_pos_of_pos pm) _ (reg.of_le (by decide))
    (current_strain_regular c hy) spec _ pb
  · intro h;apply ds
    apply mul_left_cancel₀ pm.ne'
    nlinarith only [h]
  · filter_upwards [spec,met] with y ⟨U,orth,e⟩ h
    exact h.trans (adjugate_double_strain ds orth e)

/-- The same repeated-plane foliation in the material Cartesian development
from its positive double-spectrum Gram and the original physical predicate. -/
theorem physical_material_double_leaves (c : Chart) (inc : incompressible c) {m s : ℝ}
    (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 c.base.coords,∃ U : Mat,U.transpose*U=1 ∧
      pullMetric (placed c) y=BlockStress.conjugate U (diagonal ![m,m,s])) :
    doubleLeafGerm (pullMetric (placed c)) m s c.base.coords := by
  have reg : ContDiffAt ℝ ∞ (placed c) c.base.coords:=c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)
  obtain ⟨p,pb⟩:=(paired_simple_line_pressures c inc m s).2
  exact double_leaf_from_development ds pm ps ds (reg.of_le (by decide))
    (fun i j=>(material_gram_smooth c c.hasBase i j).of_le (by decide)) spec
    (Filter.Eventually.of_forall fun y=>reconstruct_line_strain m s ds _) pb
end
end Ericksen.Repeated
