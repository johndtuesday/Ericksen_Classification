import Ericksen.UnitCylinderCartesianJet

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
open scoped ContDiff

/-- For either stress, the axial row of a rotated plane block is constant.
The inverse-stress axial diagonal is the determinant of the plane block. -/
theorem rotated_block_axial_row (a b h c x y : ℝ) (unit : x^2+y^2=1) (inv : Bool) (i : Fin 3) :
    let U : Mat := !![x,-y,0;y,x,0;0,0,1]
    jetStress inv (BlockStress.conjugate U (mixedStrainBlock a b h c)) 2 i=
      if i=2 then (if inv then a*b-h^2 else c) else 0 := by
  intro U
  have rotate : BlockStress.conjugate U (mixedStrainBlock a b h c)=
      mixedStrainBlock (a*x^2-2*h*x*y+b*y^2) (a*y^2+2*h*x*y+b*x^2) ((a-b)*x*y+h*(x^2-y^2)) c := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [BlockStress.conjugate,U,mixedStrainBlock,mul_apply,transpose_apply,Fin.sum_univ_three] <;> ring
  rw [rotate]
  cases inv <;> fin_cases i <;>
    simp [jetStress,BlockStress.conjugate,mixedStrainBlock,U,adjugate_fin_three,mul_apply,Fin.sum_univ_three] <;>
    try ring
  linear_combination (norm := ring_nf) ((a*b-h^2)*(x^2+y^2+1))*unit

/-- The axial force and all its first and second offset derivatives vanish
as required by the fixed unit-cylinder comparison, for either pressure. -/
theorem unit_cylinder_axial_pressure_rows (a b h c : ℝ) (row : PressureTest) :
    axialPressureRow row (unitScrewThirdJet (mixedStrainBlock a b h c))=0 := by
  let P := mixedStrainBlock a b h c
  let C : V → RulerColumns := fun x i j=>unitCylinderGram P x i j
  let e := fun (i : Fin 3) (_ : V)=>basisVector i
  let J := extendJet e C
  have sm := unit_cylinder_gram_smooth P
  have sm1 := sm.mono fun _ h=>physical_extend_smooth h
  let n := fun x : V=>(1+x 0)^2+(x 1)^2
  have pos : ∀ᶠ x in 𝓝 (0:V),0<n x :=
    (show Continuous n by unfold n; fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num [n]))
  have stress (t : Bool) (i : Fin 3) : (fun z=>(jetStress t ∘ C) z 2 i) =ᶠ[𝓝 (0:V)]
      fun _=>if i=2 then (if t then a*b-h^2 else c) else 0 := by
    filter_upwards [pos] with z pz
    have unit : ((1+z 0)/Real.sqrt (n z))^2+(z 1/Real.sqrt (n z))^2=1 := by
      rw [div_pow,div_pow,←add_div,Real.sq_sqrt pz.le]; exact div_self pz.ne'
    exact rotated_block_axial_row a b h c _ _ unit t i
  let F (t : Bool) := fun y : V × StrainOne=>forceReading t 2 y.2
  have af (t) (y : V × StrainOne) : AnalyticAt ℝ (F t) y := (force_reading_analytic t 2 y.2).comp analyticAt_snd
  have force (t) : (fun z=>F t (z,J z)) =ᶠ[𝓝 (0:V)] fun _=>0 := by
    filter_upwards [sm,Filter.eventually_all.mpr (fun i=>(stress t i).fderiv (𝕜:=ℝ))] with z dz der
    change forceReading t 2 (extendJet e C z)=0
    rw [measured_force _ C (dz.differentiableAt (by simp))]
    unfold divergence
    apply Finset.sum_eq_zero; intro i _
    rw [der i,fderiv_const]; rfl
  rw [unit_cylinder_measured_jet]
  cases row with
  | slope t => exact (force t).self_of_nhds
  | slopeD t i => exact (constant_offset_jets (F t) J 0 (af t) sm1 (force t) i i).1
  | slopeDD t i j => exact (constant_offset_jets (F t) J 0 (af t) sm1 (force t) i j).2
  | curl | curlD => rfl

/-- At a calibrated pure cylinder every tangent jet satisfies all
ordinary homogeneous linearized pressure equations even when its two
pitch variations are nonzero. The axial force coefficient vanishes in
both the mixed and the diagonal cylinder. -/
theorem calibrated_pitched_pressure_kernel {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {v} (i : Fin 3) (cal : readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i))
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) (row : PressureTest) :
    let o := pureCoreInclusion v
    let J := screwCartesianJet d G 1
    fderiv ℝ (pressureJetRow G row) (J o) (fderiv ℝ J o u.val)=0 := by
  intro o J
  have ref : J o=readCartesianState d G v := by
    unfold J screwCartesianJet readCartesianState; congr 1
    refine Prod.ext ?_ ?_
    · funext i; rfl
    · apply congrArg Matrix.transpose; ext a j
      fin_cases a <;> simp [o,pure_core_inclusion_apply,screwDirectorReading,correctPitchRows,directionMatrix]
  have zero : axialPressureRow row (J o)=0 := by rw [ref,cal]; exact unit_cylinder_axial_pressure_rows _ _ _ _ row
  have eq := pitched_pressure_first_variation pos inj v u row
  change _+_*axialPressureRow row (J o)=0 at eq
  simpa only [zero,mul_zero,add_zero] using eq

end
end Ericksen.Plane.CylinderModes
