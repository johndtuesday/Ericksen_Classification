import Ericksen.TiltFrame

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian Compatibility

theorem dir_comp (X Y : V → V) {x : V} (dy : DifferentiableAt ℝ Y x) (i : Fin 3) :
    dir X Y x i=along X (fun z => Y z i) x :=
  (DFunLike.congr_fun ((hasFDerivAt_pi'.mp dy.hasFDerivAt i).fderiv) _).symm

theorem dir_smul (X Y : V → V) (c : V → ℝ) {x : V}
    (dc : DifferentiableAt ℝ c x) (dy : DifferentiableAt ℝ Y x) :
    dir X (fun z => c z • Y z) x=c x • dir X Y x+along X c x • Y x := by
  simp [dir,along,fderiv_smul dc dy,add_comm]

theorem dir_add (X Y Z : V → V) {x : V} (dy : DifferentiableAt ℝ Y x)
    (dz : DifferentiableAt ℝ Z x) : dir X (fun z => Y z+Z z) x=dir X Y x+dir X Z x := by
  simp [dir,fderiv_add dy dz]

theorem vdiv_smul {c : V → ℝ} {Y : V → V} {x : V} (dc : DifferentiableAt ℝ c x) (dy : DifferentiableAt ℝ Y x) :
    vectorDiv (fun z => c z • Y z) x=c x*vectorDiv Y x+along Y c x := by
  have e (i : Fin 3) : partialD i (fun z => (c z • Y z) i) x =
      c x*partialD i (fun z => Y z i) x+Y x i*fderiv ℝ c x (basisVector i) :=
    along_product (fun _ => basisVector i) dc (differentiableAt_pi.mp dy i)
  have exp : (∑ i,Y x i*fderiv ℝ c x (basisVector i))=along Y c x := by
    unfold along; conv_rhs => rw [← basis_sum (Y x)]
    simp [map_sum,map_smul]
  simp only [vectorDiv,e,Finset.sum_add_distrib,← Finset.mul_sum,exp]

theorem angle_divergence (θ : V → ℝ) {x : V} (d : DifferentiableAt ℝ θ x) :
    vectorDiv (normal θ) x=along (tangent θ) θ x ∧ vectorDiv (tangent θ) x= -along (normal θ) θ x := by
  have exp (X : V → V) : along X θ x=∑ i,X x i*fderiv ℝ θ x (basisVector i) := by
    unfold along; conv_lhs => rw [← basis_sum (X x)]
    simp [map_sum,map_smul]
  have comp (Y : V → V) (dy : DifferentiableAt ℝ Y x) :
      vectorDiv Y x=∑ i,dir (fun _ => basisVector i) Y x i :=
    Finset.sum_congr rfl fun i _ => (dir_comp (fun _ => basisVector i) Y dy i).symm
  obtain ⟨dn,dt⟩ := angle_frame_diff θ d
  constructor
  · rw [comp _ dn,exp]; apply Finset.sum_congr rfl; intro i _
    rw [(angle_frame_derivatives θ d _).1]; simp [along,mul_comm]
  · rw [comp _ dt,exp,← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [(angle_frame_derivatives θ d _).2]; simp [along,mul_comm]

def tensor (Y X : V → V) (z : V) : Mat := fun i j => Y z i*X z j

theorem tensor_force (Y X : V → V) {x : V} (dy : DifferentiableAt ℝ Y x) (dx : DifferentiableAt ℝ X x) :
    divergence (tensor Y X) x=dir X Y x+vectorDiv X x • Y x := by
  funext i
  have pv (j : Fin 3) : partialD j (fun z => tensor Y X z i j) x=
      Y x i*partialD j (fun z => X z j) x+X x j*partialD j (fun z => Y z i) x :=
    along_product (fun _ => basisVector j) (differentiableAt_pi.mp dy i) (differentiableAt_pi.mp dx j)
  change (∑ j,partialD j (fun z => tensor Y X z i j) x)=_
  rw [Finset.sum_congr rfl (fun j _ => pv j),Finset.sum_add_distrib,← Finset.mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dir_comp _ _ dy]
  have ep : along X (fun z => Y z i) x=∑ j,X x j*partialD j (fun z => Y z i) x := by
    unfold along; conv_lhs => rw [← basis_sum (X x)]
    simp [partialD,map_sum,map_smul]
  rw [ep]; change _=_+_ * _; unfold vectorDiv; ring

def horizontalMetric (θ A M D : V → ℝ) : V → Mat :=
  let n := normal θ; let t := tangent θ
  fun z => tensor (fun y => A y • n y+M y • t y) n z + tensor (fun y => M y • n y+D y • t y) t z

/-- Cartesian divergence in the rotating quotient frame, before any pressure is imposed. -/
theorem horizontal_force (θ A M D : V → ℝ) {x : V}
    (dθ : DifferentiableAt ℝ θ x) (dA : DifferentiableAt ℝ A x)
    (dM : DifferentiableAt ℝ M x) (dD : DifferentiableAt ℝ D x) :
    let n := normal θ; let t := tangent θ
    let r := along n θ x; let s := along t θ x
    divergence (horizontalMetric θ A M D) x=
      (along n A x+along t M x+(A x-D x)*s-2*M x*r) • n x+
      (along n M x+along t D x+(A x-D x)*r+2*M x*s) • t x := by
  let n := normal θ; let t := tangent θ
  let U := fun y => A y • n y+M y • t y
  let W := fun y => M y • n y+D y • t y
  obtain ⟨dn,dt⟩ := angle_frame_diff θ dθ
  have du : DifferentiableAt ℝ U x := (dA.smul dn).add (dM.smul dt)
  have dw : DifferentiableAt ℝ W x := (dM.smul dn).add (dD.smul dt)
  have add : divergence (horizontalMetric θ A M D) x=divergence (tensor U n) x+divergence (tensor W t) x := by
    funext i; change (∑ j,fderiv ℝ (fun z => tensor U n z i j+tensor W t z i j) x (basisVector j))=_+_
    change _=(∑ j,fderiv ℝ (fun z => tensor U n z i j) x (basisVector j))+(∑ j,fderiv ℝ (fun z => tensor W t z i j) x (basisVector j))
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
    exact DFunLike.congr_fun (fderiv_add ((differentiableAt_pi.mp du i).mul (differentiableAt_pi.mp dn j))
      ((differentiableAt_pi.mp dw i).mul (differentiableAt_pi.mp dt j))) _
  dsimp only
  rw [add,tensor_force U n du dn,tensor_force W t dw dt]
  have du' := dir_add n _ _ (dA.smul dn) (dM.smul dt)
  have dw' := dir_add t _ _ (dM.smul dn) (dD.smul dt)
  change dir n U x=_ at du'; change dir t W x=_ at dw'
  rw [du',dw',dir_smul _ _ _ dA dn,dir_smul _ _ _ dM dt,dir_smul _ _ _ dM dn,dir_smul _ _ _ dD dt]
  simp only [n,t,(angle_frame_derivatives θ dθ _).1,(angle_frame_derivatives θ dθ _).2,
    (angle_divergence θ dθ).1,(angle_divergence θ dθ).2]
  funext i; simp [U,W,n,t,Pi.add_apply,Pi.smul_apply]; ring

/-- Evaluate the two longitudinal equations on the actual radial and inverse fluxes. -/
theorem longitudinal_balance (θ τ : V → ℝ) (D M : ℝ → ℝ) (k P Q : ℝ) {x : V}
    (dθ : DifferentiableAt ℝ θ x) (dτ : DifferentiableAt ℝ τ x)
    (dD : DifferentiableAt ℝ D (τ x)) (dM : DifferentiableAt ℝ M (τ x))
    (c : along (tangent θ) τ x=τ x*along (normal θ) θ x)
    (p : vectorDiv (fun z => τ z • normal θ z) x=P)
    (q : vectorDiv (fun z => (k*τ z*D (τ z)) • normal θ z+(-k*τ z*M (τ z)) • tangent θ z) x=Q) :
    let a := along (normal θ) τ x; let b := along (tangent θ) τ x
    a=P-τ x*along (tangent θ) θ x ∧ Q=k*(D (τ x)*P+τ x*deriv D (τ x)*a-τ x*deriv M (τ x)*b) := by
  let n := normal θ; let t := tangent θ
  obtain ⟨dn,dt⟩ := angle_frame_diff θ dθ
  rw [vdiv_smul dτ dn,(angle_divergence θ dθ).1] at p
  dsimp only
  refine ⟨by linarith,?_⟩
  let v := fun z => k*τ z*D (τ z)
  let w := fun z => -k*τ z*M (τ z)
  have dk := (differentiableAt_const k).mul dτ
  have dm := (differentiableAt_const (-k)).mul dτ
  have d1 := dD.comp x dτ; have d2 := dM.comp x dτ
  have dv : DifferentiableAt ℝ v x := dk.mul d1
  have dw : DifferentiableAt ℝ w x := dm.mul d2
  have plus : vectorDiv (fun z => v z • n z+w z • t z) x=vectorDiv (fun z => v z • n z) x+vectorDiv (fun z => w z • t z) x := by
    unfold vectorDiv; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    exact DFunLike.congr_fun (fderiv_add (differentiableAt_pi.mp (dv.smul dn) i) (differentiableAt_pi.mp (dw.smul dt) i)) _
  rw [plus,vdiv_smul dv dn,vdiv_smul dw dt] at q
  have v' := along_product n dk d1; have w' := along_product t dm d2
  change along n v x=_ at v'; change along t w x=_ at w'
  rw [v',w',(angle_divergence θ dθ).1,(angle_divergence θ dθ).2] at q
  have chain (X : V → V) (F : ℝ → ℝ) (df : DifferentiableAt ℝ F (τ x)) :
      along X (F ∘ τ) x=deriv F (τ x)*along X τ x := along_profile _ dτ df.hasDerivAt
  have scale (X : V → V) (K : ℝ) : along X (fun z => K*τ z) x=K*along X τ x := by simp [along,fderiv_const_mul dτ]
  simp only [v,w,n,t,chain _ _ dD,chain _ _ dM,scale,Function.comp_apply] at q
  linear_combination -q + k*D (τ x)*p - k*M (τ x)*c

end
end Ericksen.Tilt
