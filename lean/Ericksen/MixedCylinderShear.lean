import Ericksen.TransversePressureClosure
import Ericksen.StationaryForceVariation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- The two fixed angular slopes annihilate both angular–axial and radial–axial
strain in the axial image of the entire ideal tangent at a stationary mixed cylinder. -/
theorem mixed_axial_shears {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let B := physicalOperator pos inj G H k l o 1 zf
    let U := stressVariation d G false o (B u).val
    U 1 2=0 ∧ U 0 2=0 := by
  intro B
  let A := physicalOperator pos inj G H k l o 0 rf
  let U := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G false o v.val
  let W := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G true o v.val
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  have wt : U (A u) 1 1= -2*U u 1 1 := (angular_reading_weights pos inj mem block rf zf (diag 1).ne' (diag 2).ne' u).1
  have mat := mixed_material_rates pos inj mem block
  have rel (v) : 2*h*U v 1 0=(a-b)*U v 1 1 := (mat v).2.2.2
  have wt10 : U (A u) 1 0+2*U u 1 0=0 := by
    apply (mul_eq_zero.mp (b:=_) ?_).resolve_left (mul_ne_zero (by norm_num : (2:ℝ)≠0) mix)
    linear_combination rel (A u)+2*rel u+(a-b)*wt
  have angular (q : Bool) := (stationary_force_rate pos inj rf zf u q 1).symm.trans (angular_force_tangent pos inj mem u q)
  have eq := angular false
  change U (A u) 1 0+U (B u) 1 2+2*U u 1 0=0 at eq
  have z : U (B u) 1 2=0 := by linarith
  have adj10 (v) : W v 1 0= -c*U v 1 0 := by
    have e := (mixed_adjugate_rates d G a b h c v.val block).1
    rw [(mat v).1,mul_zero,sub_zero] at e; exact e
  have inv := angular true
  change W (A u) 1 0+W (B u) 1 2+2*W u 1 0=0 at inv
  have adj12 : W (B u) 1 2=h*U (B u) 0 2-a*U (B u) 1 2 :=
    (mixed_adjugate_rates d G a b h c (B u).val block).2
  rw [adj10,adj10,adj12,z,mul_zero,sub_zero] at inv
  exact ⟨z,(mul_eq_zero.mp (show h*U (B u) 0 2=0 by linear_combination inv+c*wt10)).resolve_left mix⟩

/-- At a stationary mixed cylinder the radial force has zero first variation.
The axial force variation is the radial derivative of shear plus shear. -/
theorem mixed_transverse_force_rates {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let S := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G false o v.val 0 2
    fderiv ℝ (meridianForce d G false 0) o u.val=0 ∧ fderiv ℝ (meridianForce d G false 2) o u.val=S (A u)+S u := by
  intro A S
  let B := physicalOperator pos inj G H k l o 1 zf
  let U := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G false o v.val
  have diag (i : Fin 3) : 0<mixedStrainBlock a b h c i i := by rw [←block]; exact physical_strain_diagonal_pos pos inj mem i
  have wt : U (A u) 1 1= -2*U u 1 1 := (angular_reading_weights pos inj mem block rf zf (diag 1).ne' (diag 2).ne' u).1
  have mat := mixed_material_rates pos inj mem block
  have rr (v) : U v 0 0= -U v 1 1 := (mat v).2.1
  have swap (v) : U v 2 0=S v := (mat v).2.2.1
  have axial : U (B u) 0 2=0 := (mixed_axial_shears pos inj mem block mix rf zf u).2
  constructor
  · rw [stationary_force_rate pos inj rf zf]
    change U (A u) 0 0+U (B u) 0 2+(U u 0 0-U u 1 1)=0
    rw [rr,rr,wt,axial]; ring
  · rw [stationary_force_rate pos inj rf zf]
    change U (A u) 2 0+U (B u) 2 2+U u 2 0=_
    rw [swap,swap,show U (B u) 2 2=0 from (mat (B u)).1,add_zero]

/-- The radial–axial shear differential satisfies S applied after A squared
equals S on every ideal-tangent vector, without any visibility assumption. -/
theorem mixed_radial_shear_square {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) (mix : h≠0)
    (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let S := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G false o v.val 0 2
    S (A (A u))=S u := by
  intro A S
  let B := physicalOperator pos inj G H k l o 1 zf
  let F := meridianForce d G false
  have af (i : Fin 3) := meridian_force_analytic d G false i o
  have an (i : Fin 3) (n : Fin 2) := lieReading_analytic (af i) (state_field_analytic d G n o)
  have eq : (fun x => lieReading (F 2) (stateField d G 0) x-lieReading (F 0) (stateField d G 1) x)=ᶠ[𝓝[actualLocus d G H k l] o] F 2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_transverse_pressure pos inj hx
  have z := scalar_tangent_identity u.property ((an 2 0).sub (an 0 1)) (af 2) eq
  change fderiv ℝ (fun x => lieReading (F 2) (stateField d G 0) x-lieReading (F 0) (stateField d G 1) x) o u.val=_ at z
  rw [((an 2 0).differentiableAt.hasFDerivAt.sub (an 0 1).differentiableAt.hasFDerivAt).fderiv,
    ContinuousLinearMap.sub_apply,fixed_lie_derivative (af 2) (state_field_analytic d G 0 o).differentiableAt rf,
    fixed_lie_derivative (af 0) (state_field_analytic d G 1 o).differentiableAt zf] at z
  change fderiv ℝ (F 2) o (A u).val-fderiv ℝ (F 0) o (B u).val=fderiv ℝ (F 2) o u.val at z
  have rates := mixed_transverse_force_rates pos inj mem block mix rf zf
  rw [(rates (A u)).2,(rates (B u)).1,(rates u).2,sub_zero] at z
  exact add_right_cancel (z.trans (add_comm _ _))

end
end Ericksen.Plane.CylinderModes
