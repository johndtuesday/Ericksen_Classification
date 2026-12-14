import Ericksen.DirectorPressureTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- Change of the full derivative in the similarity direction, obtained by
differentiating the co-rotation of the signed director on its germ. -/
theorem director_similarity_jet (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) (v : V) :
    fderiv ℝ (fun z=>fderiv ℝ e z v) x (Y.field x) =
      Y.rotation (fderiv ℝ e x v) - fderiv ℝ e x (v+Y.rotation v) := by
  have dj := (reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have lhs := dj.hasFDerivAt.clm_apply (similarity_field_derivative Y x)
  have rhs := Y.rotation.hasFDerivAt.comp x (reg.differentiableAt (by decide)).hasFDerivAt
  have eq := DFunLike.congr_fun (lhs.fderiv.symm.trans (moves.fderiv_eq.trans rhs.fderiv)) v
  change fderiv ℝ e x ((1:ℝ) • v+Y.rotation v)+ fderiv ℝ (fderiv ℝ e) x v (Y.field x) =
    Y.rotation (fderiv ℝ e x v) at eq
  rw [one_smul,reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) v (Y.field x)] at eq
  rw [(dj.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  change fderiv ℝ e x 0 + _ = _
  rw [map_zero,zero_add]; exact eq_sub_of_add_eq ((add_comm _ _).trans eq)

/-- Matrix form of the Cartesian director derivative in a rotating, dilating ruler. -/
def similarityJacRate (w : V) (J : Mat) : Mat := fun i j=>
  crossProduct w (fun a=>J a j) i -
    J.mulVec (basisVector j + crossProduct w (basisVector j)) i

/-- Each fixed Cartesian entry of the measured Jacobian has the specified rate. -/
theorem director_similarity_jac_rate (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) (i j : Fin 3) :
    along Y.field (fun y=>chartJac e y i j) x=similarityJacRate Y.spin (chartJac e x) i j := by
  let v:=basisVector j
  have dj := (reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dc := (dj.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).differentiableAt
  have eq : (fun y=>chartJac e y i j) =ᶠ[𝓝 x] fun y=>fderiv ℝ e y v i := by
    filter_upwards [reg.eventually (by decide)] with y h
    rw [chartJac_eq (h.differentiableAt (by decide))];rfl
  rw [Tilt.along_eq eq,←Tilt.dir_comp _ _ dc]; unfold Tilt.dir
  rw [director_similarity_jet Y reg moves v,similarityJacRate,chartJac_eq (reg.differentiableAt (by decide)),
    mat_action,Y.rotation_eq_cross,Y.rotation_eq_cross];rfl

/-- The axial part of the similarity Jacobian rate rotates as a vector and
acquires one inverse length. Its trace also acquires one inverse length. -/
theorem director_similarity_axial_trace (w : V) (J : Mat) :
    axialCurl (similarityJacRate w J)=crossProduct w (axialCurl J)-axialCurl J ∧
    (similarityJacRate w J).trace= -J.trace := by
  constructor
  · ext i;fin_cases i <;>
      simp [similarityJacRate,axialCurl,cross_apply,basisVector,mulVec,dotProduct,Fin.sum_univ_three,
        Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_two,Function.comp_apply] <;> ring
  · simp [similarityJacRate,trace,diag,cross_apply,basisVector,mulVec,dotProduct,Fin.sum_univ_three,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_two,Function.comp_apply]; ring

/-- The curl of the signed director co-rotates with weight minus one. -/
theorem director_similarity_curl (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) :
    Tilt.dir Y.field (directorCurl e) x = Y.rotation (directorCurl e x)-directorCurl e x := by
  have ent (i j : Fin 3) : DifferentiableAt ℝ (fun y=>chartJac e y i j) x :=
    (((contDiffAt_pi.mp reg i).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have diff (i j k l : Fin 3) :
      along Y.field (fun y=>chartJac e y i j-chartJac e y k l) x =
      similarityJacRate Y.spin (chartJac e x) i j - similarityJacRate Y.spin (chartJac e x) k l := by
    rw [←director_similarity_jac_rate Y reg moves,←director_similarity_jac_rate Y reg moves]
    exact DFunLike.congr_fun (fderiv_sub (ent i j) (ent k l)) _
  rw [Y.rotation_eq_cross,show crossProduct Y.spin (directorCurl e x)-directorCurl e x=_ from
    (director_similarity_axial_trace Y.spin (chartJac e x)).1.symm]
  ext i;rw [Tilt.dir_comp _ _ ((director_curl_regular reg).differentiableAt le_rfl)]
  fin_cases i
  · exact diff 2 1 1 2
  · exact diff 0 2 2 0
  · exact diff 1 0 0 1

/-- Signed Cartesian helicity has similarity weight minus one, including at its zeros. -/
theorem director_similarity_helicity (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x)
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y)) :
    along Y.field (directorHelicity e) x= -directorHelicity e x := by
  change along Y.field (fun y=>dot (e y) (directorCurl e y)) x = -dot (e x) (directorCurl e x)
  rw [Tilt.dot_derivative _ _ _ (reg.differentiableAt (by decide)) ((director_curl_regular reg).differentiableAt le_rfl),
    moves.self_of_nhds,director_similarity_curl Y reg moves]
  change dotProduct _ _ + dotProduct _ (_-_) = -dotProduct _ _
  rw [dotProduct_sub]; have sk:=Y.skew (e x) (directorCurl e x)
  change dotProduct _ _ + dotProduct _ _ = 0 at sk
  linarith only [sk]

end
end Ericksen.Plane.Dilation
