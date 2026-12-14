import Ericksen.PitchedSpeedEikonal
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)


/-- Linear projection onto the coframe and the full, signed orbit velocity. -/
def screwCoreMap : E₂₂ →L[ℝ] (AugmentedIndex → ℝ) := ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))

private theorem row_entry (A : Mat) (d : V) (i j : Fin 3) :
    BlockStress.conjugate A (diagonal d) i j=∑ k,A i k*d k*A j k := by
  unfold BlockStress.conjugate; rw [mul_apply];simp only [mul_diagonal,transpose_apply]

/-- Factor the measured tensor into the signed orthonormal director matrix and the prescribed diagonal spectrum. -/
theorem screw_strain_factor (d : V) (G : ℝ) (x : E₂₂) :
    screwTensorReading d G 1 x=BlockStress.conjugate (screwDirectorReading G 1 x) (diagonal d) := by
  ext i j; rw [row_entry]; simp only [screwTensorReading,mul_comm (d _) _]

/-- The axial entry is identical in the sheared ruler and the drift-free cylindrical ruler at every ambient state. -/
theorem screw_axial_entry_raw (d : V) (G : ℝ) :
    (fun x=>screwTensorReading d G 1 x 2 2)=stateStrain d G 2 2 ∘ screwCoreMap := by
  funext x
  have eq := congrArg (fun M : Mat=>M 2 2) (strain_factor d G (screwCoreMap x))
  change screwTensorReading d G 1 x 2 2=stateStrain d G 2 2 (screwCoreMap x)
  change stateStrain d G 2 2 (screwCoreMap x)=_ at eq
  dsimp only at eq
  rw [eq,screw_strain_factor,row_entry,row_entry]
  apply Finset.sum_congr rfl; intro k _
  simp [screwDirectorReading,correctPitchRows,directionMatrix,screwCoreMap]

/-- Differentiation of the orthogonality identity on the actual locus forces
the infinitesimal rotation in the marked cylindrical coordinates to be skew. -/
theorem screw_frame_skew {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p v} (hv : v∈idealTangent (screwLocus d G H k l) p) :
    let Q := screwDirectorReading G 1 p
    let W := matrixVariation (screwDirectorReading G 1) p v * Q.transpose
    W+W.transpose=0 := by
  intro Q W
  let U := screwDirectorReading G 1
  have a (i j : Fin 3) (x) : AnalyticAt ℝ (fun y => U y i j) x := screw_director_entry_analytic G 1 i j x
  let B := fun x => BlockStress.conjugate (U x) (diagonal (fun _ => (1:ℝ)))
  have h : matrixVariation B p v=0 := by
    ext i j
    have an : AnalyticAt ℝ (fun x => B x i j) p := by
      simp only [B,row_entry]
      exact Finset.univ.analyticAt_sum fun k _ => ((a i k _).mul analyticAt_const).mul (a j k _)
    have eq : (fun x => B x i j) =ᶠ[𝓝[screwLocus d G H k l] p] fun _ => (1:Mat) i j := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have ort := mul_eq_one_comm.mp (screw_director_orthogonal pos inj hx)
      simpa [B,U,BlockStress.conjugate,diagonal_one] using congrArg (fun N : Mat => N i j) ort
    simpa [matrixVariation] using scalar_tangent_identity hv an analyticAt_const eq
  rw [show B=_ from rfl,weighted_gram_variation U _ p v (fun i j => (a i j _).differentiableAt)] at h
  simpa [W,Q,U,diagonal_one,transpose_mul] using h

/-- At an actual fixed-data mark every zeroth-order strain variation on the
full ideal tangent is a commutator with a real skew matrix. -/
theorem screw_strain_commutator {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {p v} (mem : p∈screwLocus d G H k l) (hv : v∈idealTangent (screwLocus d G H k l) p) :
    ∃ W : Mat, W+W.transpose=0 ∧ matrixVariation (screwTensorReading d G 1) p v=
      W*screwTensorReading d G 1 p-screwTensorReading d G 1 p*W := by
  let Q := screwDirectorReading G 1 p
  let L := matrixVariation (screwDirectorReading G 1) p v
  let W := L*Q.transpose
  have ort : Q.transpose*Q=1 := screw_director_orthogonal pos inj mem
  have skew : W+W.transpose=0 := screw_frame_skew pos inj hv
  have neg : W.transpose= -W := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact skew)
  refine ⟨W,skew,?_⟩
  change matrixVariation (screwTensorReading d G 1) p v=_
  have same : screwTensorReading d G 1=fun x => BlockStress.conjugate (screwDirectorReading G 1 x) (diagonal d) :=
    funext (screw_strain_factor _ _)
  rw [same,weighted_gram_variation (screwDirectorReading G 1) d p v (fun i j => (screw_director_entry_analytic G 1 i j p).differentiableAt)]
  change L*diagonal d*Q.transpose + Q*diagonal d*L.transpose =
    W*(Q*diagonal d*Q.transpose)-(Q*diagonal d*Q.transpose)*W
  rw [sub_eq_add_neg,←Matrix.mul_neg,←neg]
  congr 1
  · simp only [W,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,ort,one_mul]
  · simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc Q.transpose Q,ort,one_mul]


/-- At a pure state the two tensor readings agree on their values. -/
theorem pure_screw_tensor (d : V) (G : ℝ) (v : AugmentedIndex → ℝ) :
    screwTensorReading d G 1 (pureCoreInclusion v)=cylindricalMatrix d G v := by
  rw [screw_strain_factor,show cylindricalMatrix d G v=_ from strain_factor d G v]
  have Q : screwDirectorReading G 1 (pureCoreInclusion v)=directionMatrix G v := by
    ext i j; fin_cases i <;> simp [screwDirectorReading,correctPitchRows,pureCoreInclusion,directionMatrix]
  rw [Q]

/-- The axial strain variation vanishes on the entire pitch-varying ideal tangent at a pure block with axial principal direction. -/
theorem screw_raw_axial_variation_zero {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l a b h c : ℝ} {v} (mem : v∈actualLocus d G H k l)
    (block : cylindricalMatrix d G v=mixedStrainBlock a b h c)
    (u : idealTangent (screwLocus d G H k l) (pureCoreInclusion v)) :
    fderiv ℝ (stateStrain d G 2 2 ∘ screwCoreMap) (pureCoreInclusion v) u.val=0 := by
  have member : pureCoreInclusion v∈screwLocus d G H k l := (pure_core_inclusion_apply v) ▸ pure_state_in_screw_locus mem
  obtain ⟨W,sk,com⟩ := screw_strain_commutator pos inj member u.property
  rw [pure_screw_tensor,block] at com
  have z := (block_commutator_entries a b h c W sk).2.1
  rw [←com] at z
  rwa [←screw_axial_entry_raw]
end
end Ericksen.Plane.CylinderModes
