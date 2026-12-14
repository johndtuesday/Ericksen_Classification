import Ericksen.CylinderSpectralRecovery

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility ScrewExterior MvPolynomial

/-- Measured strain in the rotating orthonormal ruler, with the entrywise norm. -/
def tensorValue (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) : Fin 3 → V :=
  fun a b => stateStrain d G a b x

/-- The strain map extends analytically to the entire normalized state space. -/
theorem tensor_value_analytic (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) :
    AnalyticAt ℝ (tensorValue d G) x :=
  AnalyticAt.pi (fun a => AnalyticAt.pi (fun b => scalar_poly_analytic (strainPoly d G a b) x))

/-- The column at the marked state is a valid sign anchor for the same column
at every sufficiently close actual state. The marked projection has squared length one. -/
theorem local_spectral_sign {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) (i : Fin 3) :
    let v := (directionMatrix G p).transpose i
    dotProduct v ((principalProjector d (tensorValue d G p) i).mulVec v)=1 ∧
      ∀ᶠ x in 𝓝 p, 0<dotProduct ((directionMatrix G x).transpose i) v := by
  intro v
  have ort := physical_direction_matrix pos inj mem
  have one : dotProduct v v=1 := by
    have en := congrArg (fun M : Mat => M i i) ort
    simpa [v,mul_apply,dotProduct] using en
  constructor
  · change dotProduct v ((principalProjector d (fun a b => stateStrain d G a b p) i).mulVec v)=1
    rw [strain_factor,filtered_anchor d inj _ ort]
    change dotProduct v (dotProduct v v • v)=1
    simp [one]
  · have an : AnalyticAt ℝ (fun x => dotProduct ((directionMatrix G x).transpose i) v) p :=
      Finset.univ.analyticAt_sum (fun j _ => (scalar_poly_analytic _ _).mul analyticAt_const)
    exact an.continuousAt.eventually (Ioi_mem_nhds (show 0<dotProduct v v by rw [one]; norm_num))

/-- All signed principal columns agree as germs on the actual locus with one
analytic tensor decoder per marked column. Its anchor is fixed throughout the germ. -/
theorem column_recovered_germ {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) (i : Fin 3) :
    let v := (directionMatrix G p).transpose i
    (fun x => recoverColumn d (tensorValue d G x) i v) =ᶠ[𝓝[actualLocus d G H k l] p]
      fun x => (directionMatrix G x).transpose i := by
  intro v
  filter_upwards [self_mem_nhdsWithin,(local_spectral_sign pos inj mem i).2.filter_mono nhdsWithin_le_nhds] with x hx hxv
  unfold tensorValue
  rw [strain_factor,recover_on_hemisphere d inj _ (physical_direction_matrix pos inj hx) i v hxv]

/-- A tangent invisible to the tensor value has zero first variation in every
signed principal column. Directions need only belong to the vanishing-ideal tangent. -/
theorem tensor_kernel_column {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) {u} (hu : u∈idealTangent (actualLocus d G H k l) p)
    (zero : fderiv ℝ (tensorValue d G) p u=0) (i : Fin 3) :
    fderiv ℝ (fun x => (directionMatrix G x).transpose i) p u=0 := by
  let v := (directionMatrix G p).transpose i
  have quad := (local_spectral_sign pos inj mem i).1
  have dec := recover_column_analytic d i v (tensorValue d G p) (by rw [quad]; norm_num)
  have read := tensor_value_analytic d G p
  have col : AnalyticAt ℝ (fun x => (directionMatrix G x).transpose i) p := AnalyticAt.pi (fun _ => scalar_poly_analytic _ _)
  have eq := tangent_identity hu (dec.comp read) col (column_recovered_germ pos inj mem i)
  rw [fderiv_comp _ dec.differentiableAt read.differentiableAt] at eq
  simpa [zero] using eq.symm

/-- On the full ideal tangent, a strain-invisible direction has zero in each of
the three independent ambient slots for normalized orbit velocity. -/
theorem tensor_kernel_velocity {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p} (mem : p∈actualLocus d G H k l) {u} (hu : u∈idealTangent (actualLocus d G H k l) p)
    (zero : fderiv ℝ (tensorValue d G) p u=0) (i : Fin 3) : u (.inr i)=0 := by
  let v := (directionMatrix G p).transpose i
  have quad := (local_spectral_sign pos inj mem i).1
  have dec := recover_column_analytic d i v (tensorValue d G p) (by rw [quad]; norm_num)
  let proj := (ContinuousLinearMap.proj (1 : Fin 3) : V →L[ℝ] ℝ)
  let F := fun M : Fin 3 → V => Real.sqrt G * proj (recoverColumn d M i v)
  have af : AnalyticAt ℝ F (tensorValue d G p) := analyticAt_const.mul ((proj.analyticAt _).comp dec)
  have read := tensor_value_analytic d G p
  let U := (ContinuousLinearMap.proj (.inr i) : (AugmentedIndex → ℝ) →L[ℝ] ℝ)
  have germ : F ∘ tensorValue d G =ᶠ[𝓝[actualLocus d G H k l] p] U := by
    filter_upwards [self_mem_nhdsWithin,(local_spectral_sign pos inj mem i).2.filter_mono nhdsWithin_le_nhds] with x hx hxv
    exact recovered_velocity pos inj hx i v hxv
  have eq := scalar_tangent_identity hu (af.comp read) (U.analyticAt _) germ
  rw [fderiv_comp _ af.differentiableAt read.differentiableAt,U.fderiv] at eq
  simpa [zero,U] using eq.symm

end
end Ericksen.Plane.CylinderModes
