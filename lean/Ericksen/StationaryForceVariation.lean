import Ericksen.CylindricalStressDivergence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- First variation of either material stress in an ambient state direction. -/
def stressVariation (d : V) (G : ℝ) (b : Bool) (o v : AugmentedIndex → ℝ) (i j : Fin 3) :=
  fderiv ℝ (meridianStress d G b i j) o v

/-- The adjugate differential in the two angular momentum entries at a mixed block.
The axial normal variation is kept in the formula for arbitrary ambient directions. -/
theorem mixed_adjugate_rates (d : V) (G a b h c : ℝ) {o} (v : AugmentedIndex → ℝ)
    (block : cylindricalMatrix d G o=mixedStrainBlock a b h c) :
    let U := stressVariation d G false o v
    let W := stressVariation d G true o v
    W 1 0= -c*U 1 0-h*U 2 2 ∧ W 1 2=h*U 0 2-a*U 1 2 := by
  intro U W
  let T := tensorValue d G
  let M := mixedStrainBlock a b h c
  have entry (i j : Fin 3) : fderiv ℝ (meridianStress d G true i j) o v=
      fderiv ℝ (fun T => jetStress true T i j) M U := by
    change fderiv ℝ ((fun N => jetStress true N i j) ∘ T) o v=_
    rw [fderiv_comp _ (jet_stress_analytic ..).differentiableAt (tensor_value_analytic ..).differentiableAt,
      ContinuousLinearMap.comp_apply,tensor_value_differential,show tensorValue d G o=M from block]; rfl
  constructor
  · rw [show W 1 0=_ from entry 1 0]
    simp only [jetStress,ite_true,adjugate_fin_three]
    change fderiv ℝ (fun N : RulerColumns => -(N 1 0*N 2 2)+N 1 2*N 2 0) M U=_
    rw [signed_minor_differential]
    change -(U 1 0*c+h*U 2 2)+(U 1 2*0+0*U 2 0)=_; ring
  · rw [show W 1 2=_ from entry 1 2]
    simp only [jetStress,ite_true,adjugate_fin_three]
    change fderiv ℝ (fun N : RulerColumns => -(N 0 0*N 1 2)+N 0 2*N 1 0) M U=_
    rw [signed_minor_differential]
    change -(U 0 0*0+a*U 1 2)+(U 0 2*h+0*U 1 0)=_; ring

/-- Isospectrality relates the four cylindrical entries used by the two pressure slopes. -/
theorem mixed_material_rates {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {o} (mem : o∈actualLocus d G H k l) (block : cylindricalMatrix d G o=mixedStrainBlock a b h c)
    (u : idealTangent (actualLocus d G H k l) o) :
    let U := stressVariation d G false o u.val
    U 2 2=0 ∧ U 0 0= -U 1 1 ∧ U 2 0=U 0 2 ∧ 2*h*U 1 0=(a-b)*U 1 1 := by
  intro U
  obtain ⟨W,sk,comm⟩ := physical_strain_commutator pos inj mem u.property
  rw [block] at comm
  obtain ⟨sym,zz,rr,mix⟩ := block_commutator_entries a b h c W sk
  rw [←comm] at sym zz rr mix
  have swap : U 1 0=U 0 1 := congrArg (fun N : Mat => N 0 1) sym
  exact ⟨zz,rr,congrArg (fun N : Mat => N 0 2) sym,swap ▸ mix⟩

/-- Differentiating the connection term at any state gives the same linear entry formula. -/
theorem connection_load_rate (d : V) (G : ℝ) (b : Bool) (o v : AugmentedIndex → ℝ) (i : Fin 3) :
    let U := stressVariation d G b o v
    fderiv ℝ (stressConnection d G b i) o v=(![U 0 0-U 1 1,2*U 1 0,U 2 0] : V) i := by
  intro U
  have en (i j : Fin 3) := (meridian_stress_analytic d G b i j o).differentiableAt.hasFDerivAt
  fin_cases i
  · exact DFunLike.congr_fun ((en 0 0).sub (en 1 1)).fderiv v
  · exact DFunLike.congr_fun ((en 1 0).const_mul 2).fderiv v
  · rfl

/-- At a common stationary state the variation of each force has two stress
derivatives under the tangent operators and the indicated connection contribution. -/
theorem stationary_force_rate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (rf : stateField d G 0 o=0) (zf : stateField d G 1 o=0)
    (u : idealTangent (actualLocus d G H k l) o) (b : Bool) (i : Fin 3) :
    let A := physicalOperator pos inj G H k l o 0 rf
    let B := physicalOperator pos inj G H k l o 1 zf
    let U := fun v : idealTangent (actualLocus d G H k l) o => stressVariation d G b o v.val
    fderiv ℝ (meridianForce d G b i) o u.val=
      U (A u) i 0+U (B u) i 2+(![U u 0 0-U u 1 1,2*U u 1 0,U u 2 0] : V) i := by
  intro A B U
  let T := meridianStress d G b
  have a (j : Fin 3) (n : Fin 2) := lieReading_analytic (meridian_stress_analytic d G b i j o) (state_field_analytic d G n o)
  change fderiv ℝ (fun x => lieReading (T i 0) (stateField d G 0) x+lieReading (T i 2) (stateField d G 1) x+stressConnection d G b i x) o u.val=_
  rw [(((a 0 0).differentiableAt.hasFDerivAt.add (a 2 1).differentiableAt.hasFDerivAt).add
    (stress_connection_analytic d G b i o).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,connection_load_rate,fixed_lie_derivative (meridian_stress_analytic ..)
    (state_field_analytic d G 0 o).differentiableAt rf,fixed_lie_derivative (meridian_stress_analytic ..)
    (state_field_analytic d G 1 o).differentiableAt zf]
  rfl

/-- Both angular force differentials vanish on the entire physical ideal tangent. -/
theorem angular_force_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (mem : o∈actualLocus d G H k l) (u : idealTangent (actualLocus d G H k l) o) (b : Bool) :
    fderiv ℝ (meridianForce d G b 1) o u.val=0 := by
  have sg : Real.sqrt G≠0 := by
    obtain ⟨f,s,t,r,hr,ss,_,rfl,_⟩ := mem
    exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
      (fun e => ss (dotProduct_self_eq_zero.mp e.symm)))).ne'
  have an := meridian_force_analytic d G b 1 o
  have eq : (fun x => Real.sqrt G*meridianForce d G b 1 x)=ᶠ[𝓝[actualLocus d G H k l] o] fun _ => if b then l else k := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact actual_meridian_slopes pos inj hx b
  have z := scalar_tangent_identity u.property (analyticAt_const.mul an) analyticAt_const eq
  change fderiv ℝ (fun x => Real.sqrt G*meridianForce d G b 1 x) o u.val= fderiv ℝ (fun _ : AugmentedIndex → ℝ => if b then l else k) o u.val at z
  rw [(an.differentiableAt.hasFDerivAt.const_mul _).fderiv,fderiv_const] at z
  exact (mul_eq_zero.mp z).resolve_left sg

end
end Ericksen.Plane.CylinderModes
