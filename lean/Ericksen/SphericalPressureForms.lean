import Ericksen.SphericalShapeBlocks

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Angular forward stress expressed through the radius and the shape metric. -/
def forwardBlock (G : Mat) (a b : Fin 2) := G 0 0*angularShape G a b+
  angularCovector G a*angularCovector G b/(4*G 0 0)

/-- Angular inverse stress in the same physical spherical frame. -/
def inverseBlock (G : Mat) (a b : Fin 2) := (angularShape G)⁻¹ a b/G 0 0

/-- Spherical divergence obtained by differentiating a specified angular block
of the physical Gram on the two parallel great-circle frames. -/
def blockDivergence (B : Mat → Fin 2 → Fin 2 → ℝ) (T : V → Mat) (p : V) (r : ℝ)
    (E : Mat) (a : Fin 2) := ∑ j : Fin 2,deriv (fun t=>B (circleGram T p r E j t) a j) 0

/-- The transported great-circle ruler starts at the supplied physical frame. -/
theorem circle_ruler_zero (E : Mat) (a : Fin 2) : circleRuler E a 0=E := by
  funext i;refine Fin.cases ?_ (fun b=>?_) i
  · simp [circleRuler]
  · change circleParallel E _ _ 0=_;simp [circleParallel]

/-- Orthogonal conjugation preserves symmetry and unit determinant. -/
theorem orthogonal_gram_data {T E : Mat} (sym : T.transpose=T) (vol : T.det=1) (unit : E.transpose*E=1) :
    (BlockStress.conjugate E T).transpose=BlockStress.conjugate E T ∧ (BlockStress.conjugate E T).det=1 := by
  constructor
  · simp [BlockStress.conjugate,Matrix.transpose_mul,Matrix.mul_assoc,sym]
  · simpa [BlockStress.conjugate,det_mul,vol] using BlockStress.det_square E unit

/-- Entrywise radial constancy also holds for the adjugate, by differentiating
its polynomial entries; singular matrices are allowed in this chain rule. -/
theorem adjugate_radial_degree_zero (T : V → Mat) (x v : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) x) (rad : tensorDirection T x v=0) :
    tensorDirection (fun z=>(T z).adjugate) x v=0 := by
  have row (i : Fin 3) := differentiableAt_pi.mpr (reg i)
  have dt := differentiableAt_pi.mpr row
  have dz : fderiv ℝ T x v=0 := by
    ext i j
    have d := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp dt.hasFDerivAt i) j
    exact (DFunLike.congr_fun d.fderiv v).symm.trans (congrArg (fun M : Mat=>M i j) rad)
  ext i j
  have h := (jet_stress_analytic true i j (T x)).differentiableAt.hasFDerivAt.comp x dt.hasFDerivAt
  change fderiv ℝ ((fun M : Mat=>jetStress true M i j) ∘ T) x v=0
  exact (DFunLike.congr_fun h.fderiv v).trans ((congrArg (fderiv ℝ (fun Z : RulerColumns=>jetStress true Z i j) (T x)) dz).trans (map_zero _))

/-- Both angular force formulas in a physical cone frame. The hypotheses
are local symmetry, unit volume, a nonzero radial Gram entry and degree zero
in the radial direction at the mark. No angular pressure formula is assumed. -/
theorem paired_angular_forces (T : V → Mat) (p : V) (r : ℝ) (E : Mat) (a : Fin 2)
    (unit : E.transpose*E=1) (reg : ∀ i j,DifferentiableAt ℝ (fun z=>T z i j) (p+r • E 0))
    (rad : tensorDirection T (p+r • E 0) (E 0)=0)
    (laws : ∀ᶠ z in 𝓝 (p+r • E 0),(T z).transpose=T z ∧ (T z).det=1)
    (nz : BlockStress.conjugate E (T (p+r • E 0)) 0 0≠0) :
    let x:=p+r • E 0
    let G:=BlockStress.conjugate E (T x)
    r*dot (E a.succ) (divergence T x)=blockDivergence forwardBlock T p r E a+3/2*angularCovector G a ∧
    r*dot (E a.succ) (divergence (fun z=>(T z).adjugate) x)=blockDivergence inverseBlock T p r E a-
      3/(2*(G 0 0)^2)*((angularShape G)⁻¹.mulVec (angularCovector G) a) := by
  intro x G
  have frame := orthogonal_gram_data laws.self_of_nhds.1 laws.self_of_nhds.2 unit
  have bk := spherical_shape_blocks G frame.1 frame.2 nz
  have eq (j : Fin 2) : circleGram T p r E j 0=G := by simp [circleGram,circle_ruler_zero,coneCircle,x,G]
  have dc (j : Fin 2) : ContinuousAt (fun t=>circleGram T p r E j t 0 0) 0 := by
    let N := fun t : ℝ=>Real.cos t • E 0+Real.sin t • E j.succ
    have dn : HasDerivAt N (E j.succ) 0 := by simpa [N] using
      (((Real.hasDerivAt_cos 0).smul_const (E 0)).add ((Real.hasDerivAt_sin 0).smul_const (E j.succ)))
    have h := curve_tensor_derivative (T:=T) (by simpa [coneCircle] using reg)
      (cone_circle_velocity p r E j.succ) dn dn
    simpa only [circleGram,conjugate_reading,circleRuler,Fin.cases_zero,N] using h.continuousAt
  have sphere (j : Fin 2) : ∀ᶠ t : ℝ in 𝓝 0,
      let g:=circleGram T p r E j t
      forwardBlock g a j=g a.succ j.succ ∧ inverseBlock g a j=g.adjugate a.succ j.succ := by
    have h0 : circleGram T p r E j 0 0 0≠0 := by rwa [eq]
    have near := (cone_circle_velocity p r E j.succ).continuousAt.tendsto
    simp only [coneCircle,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at near
    filter_upwards [near.eventually laws,(dc j).eventually_ne h0] with t law nt
    have gram := orthogonal_gram_data law.1 law.2 (circle_ruler_orthogonal E unit j t)
    have b := spherical_shape_blocks (circleGram T p r E j t) gram.1 gram.2 nt
    exact ⟨(b.2.1 a j).symm,(b.2.2.1 a j).symm⟩
  have read (S : V → Mat) (j : Fin 2) (t : ℝ) :
      circleGram S p r E j t a.succ j.succ=readTensor (S (coneCircle p r E j.succ t))
      (circleParallel E j.succ a.succ t) (circleParallel E j.succ j.succ t) :=
    conjugate_reading _ _ _ _
  have replaceF : blockDivergence forwardBlock T p r E a=sphereBlockDiv T p r E a.succ :=
    Finset.sum_congr rfl fun j _=>Filter.EventuallyEq.deriv_eq ((sphere j).mono fun t h=>h.1.trans (read T j t))
  let U := fun z=>(T z).adjugate
  have replaceI : blockDivergence inverseBlock T p r E a=sphereBlockDiv U p r E a.succ := by
    apply Finset.sum_congr rfl;intro j _
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [sphere j] with t h
    exact h.2.trans ((congrArg (fun m : Mat=>m a.succ j.succ) (circle_gram_adjugate T p r E j t unit)).symm.trans (read U j t))
  have sy (i j : Fin 3) : T x i j=T x j i := congrArg (fun M : Mat=>M j i) laws.self_of_nhds.1
  have su : (U x).transpose=U x := (Matrix.adjugate_transpose _).trans (congrArg Matrix.adjugate laws.self_of_nhds.1)
  have du := differentiableAt_pi.mpr fun i=>differentiableAt_pi.mpr (reg i)
  have iu := angular_cone_divergence U p r E a unit (fun i j=>(jet_stress_analytic true i j _).differentiableAt.comp _ du)
    (adjugate_radial_degree_zero T x _ reg rad) (fun i j=>congrArg (fun m : Mat=>m j i) su)
  rw [replaceF,replaceI,angular_cone_divergence T p r E a unit reg rad sy,iu]
  have h := bk.2.2.2 a
  have mixed : readTensor (U x) (E a.succ) (E 0)=G.adjugate a.succ 0 := by
    rw [←conjugate_reading,BlockStress.adjugate_conj E (T x) unit]
  constructor
  · rw [←conjugate_reading];dsimp [G,angularCovector,x];ring
  · rw [mixed,h];ring

end
end Ericksen.Plane.Dilation
