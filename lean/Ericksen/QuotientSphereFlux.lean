import Ericksen.MatchedEulerTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The radius, meridional tangent and unit azimuth tangent in the physical ruler. -/
def shellUnitRow (U : Mat) (i : Fin 3) (z : ℝ×ℝ) : V := U.mulVec (polarDirections z.1 z.2 i)

/-- The angular derivative of the unit azimuth tangent at fixed colatitude.
This regular formula also holds at the coordinate poles. -/
theorem polar_azimuth_tangent_jet (s t : ℝ) :
    HasDerivAt (fun u=>polarDirections s u 2)
      ((-Real.sin s) • polarDirections s t 0-Real.cos s • polarDirections s t 1) t := by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i <;> simp [polarDirections,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · convert (Real.hasDerivAt_sin t).neg using 1
    linear_combination -Real.cos t*Real.sin_sq_add_cos_sq s
  · convert Real.hasDerivAt_cos t using 1
    linear_combination -Real.sin t*Real.sin_sq_add_cos_sq s
  · convert hasDerivAt_const t (0:ℝ) using 1;ring

/-- Physical angular velocities and the two frame accelerations used for
the oriented flux divergence, in any fixed Cartesian ruler. -/
theorem shell_flux_coordinate_jets (q : V) (U : Mat) (s t : ℝ) :
    let n:=shellUnitRow U 0 (s,t);let m:=shellUnitRow U 1 (s,t);let a:=shellUnitRow U 2 (s,t)
    HasDerivAt (fun u=>regularShellMark q U (u,t)) m s ∧
    HasDerivAt (fun u=>regularShellMark q U (s,u)) (Real.sin s • a) t ∧
    HasDerivAt (fun u=>shellUnitRow U 1 (u,t)) (-n) s ∧
    HasDerivAt (fun u=>shellUnitRow U 2 (s,u)) ((-Real.sin s) • n-Real.cos s • m) t ∧
    HasDerivAt (fun u=>shellUnitRow U 0 (s,u)) (Real.sin s • a) t := by
  intro n m a
  let L:=Cartesian.linear U
  obtain ⟨vr,vm⟩:=polar_meridian_jets s t
  have va:=(polar_azimuth_jets s t).1
  have az:=polar_azimuth_tangent_jet s t
  have dm:=L.hasFDerivAt.comp_hasDerivAt s vr;have da:=L.hasFDerivAt.comp_hasDerivAt t va
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [regularShellMark,shellPoint,one_smul,L,Cartesian.linear_apply,Function.comp_def] using dm.const_add q
  · simpa only [regularShellMark,shellPoint,one_smul,L,map_smul,Cartesian.linear_apply,Function.comp_def] using da.const_add q
  · simpa only [L,map_neg,Cartesian.linear_apply,Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt s vm
  · simpa only [L,map_sub,map_smul,Cartesian.linear_apply,Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t az
  · simpa only [L,map_smul,Cartesian.linear_apply,Function.comp_def] using da

/-- Oriented angular flux on the source quotient. Subtracting the spin
times the radial component converts ordinary longitude to co-rotating longitude. -/
def angularQuotientFlux (A : V→V) (q : V) (U : Mat) (ω : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  let n:=shellUnitRow U 0 z;let m:=shellUnitRow U 1 z;let a:=shellUnitRow U 2 z
  let v:=A (regularShellMark q U z);let S:=Real.sin z.1
  (S*dot m v,dot a v-ω*S*dot n v)

/-- Regularity of the actual flux and exact cancellation at the chart edges
for a single-valued physical field on the whole source sphere. -/
theorem angular_quotient_flux_edges (A : V→V) (q : V) (U : Mat) (ω : ℝ)
    (reg : ∀ z,ContDiffAt ℝ 1 A (regularShellMark q U z)) :
    let J:=angularQuotientFlux A q U ω
    ContDiff ℝ 1 J ∧ (∀ s,(J (s,2*Real.pi)).2=(J (s,0)).2) ∧
      ∀ t,(J (0,t)).1=0 ∧ (J (Real.pi,t)).1=0 := by
  intro J
  have v (z) : ContDiffAt ℝ 1 (fun y=>A (regularShellMark q U y)) z:=
    (reg z).comp z (((regular_shell_mark_smooth q U).of_le (by decide)).contDiffAt)
  have u (i : Fin 3) (z) : ContDiffAt ℝ 1 (shellUnitRow U i) z:=((regular_shell_frame_smooth U i).of_le (by decide)).contDiffAt
  have si : ContDiff ℝ 1 (fun z : ℝ×ℝ=>Real.sin z.1):=Real.contDiff_sin.comp contDiff_fst
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z=>(si.contDiffAt.mul (sphere_pairing_regular (u 1 z) (v z))).prodMk
    ((sphere_pairing_regular (u 2 z) (v z)).sub ((contDiffAt_const.mul si.contDiffAt).mul (sphere_pairing_regular (u 0 z) (v z))))),?_,?_⟩
  · intro s;have turn:=polar_frame_period s 0
    simp only [zero_add] at turn;simp only [J,angularQuotientFlux,shellUnitRow,regularShellMark,shellPoint,turn]
  · intro t;simp [J,angularQuotientFlux]

/-- Exact divergence of the projected angular flux, with a general defect W
in the equivariance of the Cartesian vector field. The factor three comes
from the radial area change and the degree-one transport law. -/
theorem angular_quotient_divergence (A : V→V) (Y : Generator 1) (q : V) (U : Mat) (ω : ℝ)
    (cy : Y.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ) (W : V)
    (reg : ContDiffAt ℝ 1 A (regularShellMark q U z))
    (law : let x:=regularShellMark q U z; fderiv ℝ A x (Y.field x)=A x+Y.rotation (A x)+W) :
    let x:=regularShellMark q U z;let n:=x-q;let J:=angularQuotientFlux A q U ω
    fderiv ℝ (fun u=>(J u).1) z (1,0)+fderiv ℝ (fun u=>(J u).2) z (0,1)=
      Real.sin z.1*(vectorDiv A x-3*dot n (A x)-dot n W) := by
  intro x n J
  let m:=shellUnitRow U 1 z;let a:=shellUnitRow U 2 z;let S:=Real.sin z.1;let C:=Real.cos z.1
  let L:=fderiv ℝ A x
  have rad : shellUnitRow U 0 z=n:=by simp [x,n,regularShellMark,shellPoint,shellUnitRow]
  obtain ⟨vm,va,dm,da,dn⟩:=shell_flux_coordinate_jets q U z.1 z.2
  change HasDerivAt _ (-shellUnitRow U 0 z) _ at dm
  rw [rad] at dm
  change HasDerivAt _ ((-S) • shellUnitRow U 0 z-C • m) _ at da
  rw [rad] at da
  have dr:=reg.differentiableAt le_rfl
  have hm:=dr.hasFDerivAt.comp_hasDerivAt z.1 vm
  have ha:=dr.hasFDerivAt.comp_hasDerivAt z.2 va
  have d1:=((Real.hasDerivAt_sin z.1).mul (sphere_pairing_jet dm hm)).deriv
  have d2:=((sphere_pairing_jet da ha).sub ((sphere_pairing_jet dn ha).const_mul (ω*S))).deriv
  have si : ContDiffAt ℝ 1 (fun y : ℝ×ℝ=>Real.sin y.1) z:=(Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have v:=reg.comp z (((regular_shell_mark_smooth q U).of_le (show (1:WithTop ℕ∞)≤2 by decide)).contDiffAt)
  have u (i : Fin 3) : ContDiffAt ℝ 1 (shellUnitRow U i) z:=((regular_shell_frame_smooth U i).of_le (by decide)).contDiffAt
  have jf : ContDiffAt ℝ 1 J z:=(si.mul (sphere_pairing_regular (u 1) v)).prodMk
    ((sphere_pairing_regular (u 2) v).sub ((contDiffAt_const.mul si).mul (sphere_pairing_regular (u 0) v)))
  have r:=jf.differentiableAt le_rfl
  have t:=r.fst.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have p:=r.snd.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  rw [←t.deriv,←p.deriv]
  have deriv1 : deriv (fun s=>(J (s,z.2)).1) z.1=C*dot m (A x)+S*(dot (-n) (A x)+dot m (L m)):=d1
  have deriv2 : deriv (fun t=>(J (z.1,t)).2) z.2=dot ((-S) • n-C • m) (A x)+dot a (L (S • a))-
      ω*S*(dot (S • a) (A x)+dot n (L (S • a))):=by simpa only [rad] using d2
  change deriv (fun s=>(J (s,z.2)).1) z.1+deriv (fun t=>(J (z.1,t)).2) z.2=_
  rw [deriv1,deriv2]
  have rot:=(shell_rotation_read Y U 1 ω ort det spin (polarDirections z.1 z.2 0))
  rw [(polar_spin_actions z.1 z.2).1] at rot
  simp only [one_smul,map_smul,Cartesian.linear_apply] at rot
  change Y.rotation (shellUnitRow U 0 z)=ω • S • a at rot
  rw [rad] at rot
  have vel:=proper_centered_velocity Y q x cy
  change Y.field x=n+Y.rotation n at vel
  change L (Y.field x)=A x+Y.rotation (A x)+W at law
  rw [vel,rot,map_add,map_smul,map_smul] at law
  have pr:=congrArg (dotProduct n) law
  have sk:=Y.skew n (A x)
  change dotProduct (Y.rotation n) (A x)+dotProduct n (Y.rotation (A x))=0 at sk
  rw [rot] at sk
  have tr:=pressure_divergence_in_ruler dr _ (polar_directions_orthogonal U ort z.1 z.2)
  simp only [Fin.sum_univ_three] at tr
  change vectorDiv A x=dotProduct (shellUnitRow U 0 z) (L (shellUnitRow U 0 z))+dotProduct m (L m)+dotProduct a (L a) at tr
  rw [rad] at tr
  simp only [dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul] at pr sk
  simp only [show dot=fun (u v : V)=>dotProduct u v from rfl,map_smul,neg_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,tr]
  linear_combination -S*pr-S*sk

end
end Ericksen.Plane.Dilation
