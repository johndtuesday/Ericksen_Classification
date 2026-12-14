import Ericksen.MeridianForcePotential

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- A local scalar potential evaluated on the normalized meridian fields has
the axial component as its exterior bracket correction. -/
theorem meridian_potential_commutator {p : P → ℝ} {y : P} (reg : ContDiffAt ℝ 2 p y) :
    lieReading (lieReading p (meridianInputField 1)) (meridianInputField 0) y-
      lieReading (lieReading p (meridianInputField 0)) (meridianInputField 1) y=
        lieReading p (meridianInputField 1) y := by
  have d := (reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have sym := reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    (meridianInputField 0 y) (meridianInputField 1 y)
  unfold lieReading
  rw [fderiv_clm_apply d (meridianInputField 1).differentiableAt,fderiv_clm_apply d (meridianInputField 0).differentiableAt]
  change fderiv ℝ p y (fderiv ℝ (meridianInputField 1) y (meridianInputField 0 y))+
    fderiv ℝ (fderiv ℝ p) y (meridianInputField 0 y) (meridianInputField 1 y)-
    (fderiv ℝ p y (fderiv ℝ (meridianInputField 0) y (meridianInputField 1 y))+
    fderiv ℝ (fderiv ℝ p) y (meridianInputField 1 y) (meridianInputField 0 y))=_
  rw [sym,add_sub_add_right_eq_sub,←map_sub,meridian_input_bracket]

/-- Forward force in direction i read from the first part of the Cartesian third jet. -/
def recordedForce (d : V) (G : ℝ) (i : Fin 3) (x : AugmentedIndex → ℝ) :=
  forceReading false i (readCartesianState d G x).1.1

/-- Analyticity of the recorded material force as an ambient state reading. -/
theorem recorded_force_analytic (d : V) (G : ℝ) (i : Fin 3) (x) : AnalyticAt ℝ (recordedForce d G i) x :=
  by
    let proj : StrainThree →L[ℝ] StrainOne := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
    exact (force_reading_analytic false i _).comp ((proj.analyticAt _).comp (read_cartesian_analytic d G x))

/-- On the physical locus the recorded forward force has vanishing exterior
derivative on the material meridian, with the axial bracket term. -/
theorem recorded_force_closure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    lieReading (recordedForce d G 2) (stateField d G 0) x-
      lieReading (recordedForce d G 0) (stateField d G 1) x=recordedForce d G 2 x := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let G := dot s.spin s.spin
  let y : P := ![r,0]
  obtain ⟨p,Ξ,smooth,base,diff,fields,near⟩ := meridian_pressure_patch f s t y hr pos inj ss pure push rad
  have rate (i b : Fin 2) :
      lieReading (recordedForce d G (meridianAxis i)) (stateField d G b) (Ξ y)=
      lieReading (lieReading p (meridianInputField i)) (meridianInputField b) y := by
    have eq : recordedForce d G (meridianAxis i) ∘ Ξ =ᶠ[𝓝 y] lieReading p (meridianInputField i) :=
      near.mono fun _ h => h i
    have h := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (meridianInputField b y)
    rw [fderiv_comp _ (recorded_force_analytic ..).differentiableAt diff,ContinuousLinearMap.comp_apply,fields] at h
    exact h
  have h := meridian_potential_commutator smooth
  rw [←rate 1 0,←rate 0 1] at h
  have v : recordedForce d G 2 (Ξ y)=lieReading p (meridianInputField 1) y := near.self_of_nhds 1
  rw [←v,base] at h
  exact h

/-- The transverse pressure law holds on the physical fixed-data state locus
in radial, angular and axial tensor variables. -/
theorem actual_transverse_pressure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) :
    lieReading (meridianForce d G false 2) (stateField d G 0) x-
      lieReading (meridianForce d G false 0) (stateField d G 1) x=meridianForce d G false 2 x := by
  have rate (i : Fin 3) (n : Fin 2) :
      lieReading (recordedForce d G i) (stateField d G n) x=
        lieReading (meridianForce d G false i) (stateField d G n) x := by
    apply scalar_tangent_identity (realized_in_tangent (actual_field_velocity pos inj mem n))
      (recorded_force_analytic ..) (meridian_force_analytic ..)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact physical_meridian_force pos inj hy false i
  rw [←rate,←rate,←physical_meridian_force pos inj mem]
  exact recorded_force_closure pos inj mem

end
end Ericksen.Plane.CylinderModes
