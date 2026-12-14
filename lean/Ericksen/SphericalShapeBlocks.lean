import Ericksen.SphericalConeFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Matrix

/-- The angular components of the radius differential read from a spherical Gram matrix. -/
def angularCovector (G : Mat) : Fin 2 → ℝ := fun a=>2*G a.succ 0

/-- The angular metric of the normalized image direction is the Schur complement
of the radial Gram entry, divided by that entry. -/
def angularShape (G : Mat) : Matrix (Fin 2) (Fin 2) ℝ := fun a b=>
  (G a.succ b.succ-G a.succ 0*G b.succ 0/G 0 0)/G 0 0

/-- Forward, inverse and mixed blocks of a unit-determinant symmetric spherical
Gram, with both components of the radius differential allowed to be nonzero. -/
theorem spherical_shape_blocks (G : Mat) (sym : G.transpose=G) (vol : G.det=1)
    (nz : G 0 0≠0) :
    let N:=G 0 0
    let H:=angularShape G
    let dN:=angularCovector G
    H.det=1/N^3 ∧
    (∀ a b,G a.succ b.succ=N*H a b+dN a*dN b/(4*N)) ∧
    (∀ a b,G.adjugate a.succ b.succ=H⁻¹ a b/N) ∧
    ∀ a,G.adjugate a.succ 0= -(H⁻¹.mulVec dN a)/(2*N^2) := by
  intro N H dN
  have flip (i j : Fin 3) : G j i=G i j := congrArg (fun g : Mat=>g i j) sym
  have g01 := flip 1 0
  have g02 := flip 2 0
  have g12 := flip 2 1
  have det := vol
  simp only [det_fin_three,g01,g02,g12] at det
  have hd : H.det=1/N^3 := by
    calc
      H.det=G.det/N^3 := by
        simp [H,N,angularShape,det_fin_two,det_fin_three,g01,g02,g12];field_simp [nz];ring
      _=_ := by rw [vol]
  have invH : H⁻¹=N^3 • H.adjugate := by rw [Matrix.inv_def,hd];simp [Ring.inverse_eq_inv']
  refine ⟨hd,?_,?_,?_⟩
  · intro a b;dsimp [H,dN,N,angularShape,angularCovector];field_simp [nz];ring
  · intro a b;rw [invH];fin_cases a <;> fin_cases b <;>
      simp [H,N,angularShape,adjugate_fin_three,adjugate_fin_two,g01,g02,g12] <;> field_simp [nz] <;> ring
  · intro a;rw [invH];fin_cases a <;>
      simp [H,N,dN,angularCovector,angularShape,adjugate_fin_three,adjugate_fin_two,
        Matrix.mulVec,dotProduct,Fin.sum_univ_two,g01,g02,g12] <;> field_simp [nz] <;> ring

/-- The change of Cartesian ruler reads the tensor in the two row directions. -/
theorem conjugate_reading (T E : Mat) (i j : Fin 3) :
    BlockStress.conjugate E T i j=readTensor T (E i) (E j) := by
  unfold BlockStress.conjugate readTensor
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1;ext a;congr 1;ext b;ring

/-- Rotating a radial and one angular row gives the spherical frame along a great circle. -/
def circleRuler (E : Mat) (a : Fin 2) (t : ℝ) : Mat := Fin.cases
  (Real.cos t • E 0+Real.sin t • E a.succ) (fun b=>circleParallel E a.succ b.succ t)

/-- Parallel great-circle transport preserves orthonormality for either angular ray. -/
theorem circle_ruler_orthogonal (E : Mat) (unit : E.transpose*E=1) (a : Fin 2) (t : ℝ) :
    (circleRuler E a t).transpose*circleRuler E a t=1 := by
  ext i j
  have h := congrArg (fun Q : Mat=>Q i j) unit
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] at h ⊢
  rw [←h]
  have row₁ : circleRuler E a t 1=circleParallel E a.succ 1 t := rfl
  have row₂ : circleRuler E a t 2=circleParallel E a.succ 2 t := rfl
  rw [row₁,row₂]
  fin_cases a <;> simp [circleRuler,circleParallel,Pi.smul_apply,smul_eq_mul]
  · linear_combination (norm := ring) (E 0 i*E 0 j + E 1 i*E 1 j)*(Real.sin_sq_add_cos_sq t)
  · linear_combination (norm := ring) (E 0 i*E 0 j+E 2 i*E 2 j)*(Real.sin_sq_add_cos_sq t)

/-- Spherical Gram along a physical great circle, including the transported angular frame. -/
def circleGram (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2) (t : ℝ) : Mat :=
  BlockStress.conjugate (circleRuler E a t) (T (coneCircle p r E a.succ t))

/-- The adjugate of the moving Gram represents the inverse physical tensor when
the volume determinant is one. This conjugation identity holds at every angle. -/
theorem circle_gram_adjugate (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2) (t : ℝ)
    (unit : E.transpose*E=1) :
    circleGram (fun x=>(T x).adjugate) p r E a t=(circleGram T p r E a t).adjugate :=
  (BlockStress.adjugate_conj _ _ (circle_ruler_orthogonal E unit a t)).symm

end
end Ericksen.Plane.Dilation
