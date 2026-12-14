import Ericksen.PosedCylinderGradient
import Ericksen.PhysicalSimilarityBracket

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Compatibility Cartesian Matrix Meridian

/-- The axial translations of a marked logarithmic cylinder in its
original source and target Cartesian coordinates. -/
def cylinderAxialPair {c : Chart} (m : MarkedCylinder c) : KillingData × KillingData :=
  ((0,m.g.Q.mulVec (basisVector 2)),(0,m.E • m.h.Q.mulVec (basisVector 2)))

private theorem fixed_axis (θ : ℝ) : (F3.rotation θ).mulVec (basisVector 2)=basisVector 2 := by
  ext i; fin_cases i <;> simp [F3.rotation,mulVec,dotProduct,Fin.sum_univ_three,basisVector]

/-- The physical derivative carries the constant material axial vector
to the constant spatial one on a Cartesian neighborhood of the base. -/
theorem marked_cylinder_axial_match {c : Chart} (m : MarkedCylinder c) :
    cylinderAxialPair m ∈ matchedKillingSpace c := by
  have mp : map (m.g.act ∘ F3.source) (𝓝 m.o)=𝓝 c.base.coords := by
    rw [←Filter.map_map,F3.source_map_nhds _ m.regular,m.g.map_act]
    exact congrArg nhds m.mark
  change ∀ᶠ x in 𝓝 c.base.coords,_
  rw [←mp]
  change ∀ᶠ q in 𝓝 m.o,_
  filter_upwards [marked_cylinder_gradient m] with q grad
  simp only [Function.comp_apply,cylinderAxialPair,KillingData.field,LinearMap.zero_apply,zero_add,map_zero] 
  rw [←mat_action,show jac (placed c) (m.g.act (F3.source q))=_ from grad]
  have S : (posedPolarFrame m.g (q 1)).transpose.mulVec (m.g.Q.mulVec (basisVector 2))=basisVector 2 := by
    rw [posedPolarFrame,transpose_mul,mulVec_mulVec,Matrix.mul_assoc _ m.g.Q.transpose,m.g.orthogonal,mul_one]
    have h := congrArg ((F3.rotation (q 1)).transpose.mulVec) (fixed_axis (q 1))
    simpa only [mulVec_mulVec,F3.rotation_transpose_mul,one_mulVec] using h.symm
  have L : (logShearBlock m.A m.M m.K m.E).mulVec (basisVector 2)=m.E • basisVector 2 := by
    ext i; fin_cases i <;> simp [logShearBlock,mulVec,dotProduct,Fin.sum_univ_three,basisVector]
  simp only [←mulVec_mulVec,S,L,mulVec_smul]
  simp only [posedPolarFrame,←mulVec_mulVec,fixed_axis]

/-- The axial source translation is nonzero for every orthogonal
material pose, including orientation-reversing ones. -/
theorem marked_cylinder_axis_ne_zero {c : Chart} (m : MarkedCylinder c) :
    (cylinderAxialPair m).1.2≠0 := by
  intro eq
  change m.g.Q.mulVec (basisVector 2)=0 at eq
  have h := congrArg m.g.Q.transpose.mulVec eq
  rw [mulVec_mulVec,m.g.orthogonal,one_mulVec,mulVec_zero] at h
  have z := congrFun h 2
  norm_num [basisVector] at z

/-- A marked F5 germ and a matched Killing pair with nonzero
source spin give at least two linearly independent physical pairs. -/
theorem marked_cylinder_rank_lower_bound {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (spin : s.spin≠0)
    (rot : ∀ᶠ z in 𝓝 c.base.coords,fderiv ℝ (placed c) z (s.field z)=t.field (placed c z)) :
    2 ≤ Module.finrank ℝ (matchedKillingSpace c) := by
  let A : matchedKillingSpace c := ⟨cylinderAxialPair m,marked_cylinder_axial_match m⟩
  let R : matchedKillingSpace c := ⟨(s.data,t.data),by
    change ∀ᶠ z in 𝓝 c.base.coords,_
    simpa only [Generator.data_field] using rot⟩
  have nz : A≠0 := fun eq => marked_cylinder_axis_ne_zero m (congrArg (fun v : matchedKillingSpace c => v.val.1.2) eq)
  have pos : 0<Module.finrank ℝ (matchedKillingSpace c) := by
    letI : Nontrivial (matchedKillingSpace c) := ⟨A,0,nz⟩
    exact Module.finrank_pos
  by_contra! bad
  have dim : Module.finrank ℝ (matchedKillingSpace c)=1 := by omega
  obtain ⟨μ,h⟩ := (finrank_eq_one_iff_of_nonzero' A nz).mp dim R
  apply spin
  have h' : s.spin=μ • (0:V) := congrArg (fun v : matchedKillingSpace c => v.val.1.1) h.symm
  simpa only [smul_zero] using h'

end
end Ericksen.Plane
