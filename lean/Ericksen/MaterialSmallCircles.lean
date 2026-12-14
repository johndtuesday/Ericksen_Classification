import Ericksen.MaterialRoundMarks
import Ericksen.IntrinsicSphereFrame

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility

/-- A radius-R plane circle through the marked radial point q+ρ E₀. Tilting
the normal by sine k=R/ρ keeps its affine plane perpendicular to its center
displacement. Its second in-plane direction is the third orthonormal row. -/
def materialTiltedPlane (q : V) (ρ R k h : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (unit : k^2+h^2=1) : MaterialRoundPlane where
  origin := q+ρ • E 0-R • (k • E 0+(-h) • E 1)
  u := k • E 0+(-h) • E 1
  v := E 2
  uu := by
    change dotProduct _ _=_
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      show ∀ i j,dotProduct (E i) (E j)=if i=j then 1 else 0 from sphere_row_dot ort]
    norm_num; linarith [unit]
  vv := by simpa using sphere_row_dot ort 2 2
  uv := by
    change dotProduct _ _=_
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,
      show ∀ i j,dotProduct (E i) (E j)=if i=j then 1 else 0 from sphere_row_dot ort]
    simp [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]

/-- The tilted circle meets the material mark at parameter zero, and the
displacement of its center is perpendicular to both in-plane unit directions. -/
theorem material_tilted_normal (q : V) (ρ R k h : ℝ) (E : Mat) (ort : E.transpose*E=1)
    (unit : k^2+h^2=1) (radius : ρ*k=R) :
    let P:=materialTiltedPlane q ρ R k h E ort unit
    roundParam P R 0=q+ρ • E 0 ∧ dot (P.origin-q) P.u=0 ∧ dot (P.origin-q) P.v=0 := by
  intro P
  have center : P.origin-q=ρ • E 0-R • P.u := by dsimp [P,materialTiltedPlane];abel
  have u : dotProduct (E 0) P.u=k := by
    change dotProduct _ (k • E 0+(-h) • E 1)=_
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,
      show ∀ i j,dotProduct (E i) (E j)=if i=j then 1 else 0 from sphere_row_dot ort]
    norm_num
  have v : dotProduct (E 0) P.v=0 := by simpa [P,materialTiltedPlane] using sphere_row_dot ort 0 2
  refine ⟨?_,?_,?_⟩
  · simp [roundParam,meridianCircle,P,materialTiltedPlane]
  · rw [center]; change dotProduct _ _=_
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,u,show dotProduct P.u P.u=1 from P.uu]
    simp [smul_eq_mul,radius]
  · rw [center];change dotProduct _ _=_
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,v,show dotProduct P.u P.v=0 from P.uv];simp

/-- A normal centered plane cuts a single sphere: every phase has exactly
the same squared distance to q, including the distinguished phase zero. -/
theorem material_round_sphere (P : MaterialRoundPlane) (q : V) (R s : ℝ)
    (nu : dot (P.origin-q) P.u=0) (nv : dot (P.origin-q) P.v=0) :
    let z:=roundParam P R s-q
    dot z z=dot (P.origin-q) (P.origin-q)+R^2 := by
  let a:=R*Real.cos (s/R);let b:=R*Real.sin (s/R)
  let v:=a • P.u+b • P.v
  have orth : dotProduct (P.origin-q) v=0 := by
    unfold v;rw [dotProduct_add,dotProduct_smul,dotProduct_smul,
      show dotProduct (P.origin-q) P.u=0 from nu,show dotProduct (P.origin-q) P.v=0 from nv];simp
  have diff : roundParam P R s-q=P.origin-q+v := by simp [roundParam,meridianCircle,v,a,b];abel
  dsimp only;rw [diff];change dotProduct _ _=dotProduct (P.origin-q) (P.origin-q)+R^2
  rw [add_dotProduct,dotProduct_add (P.origin-q) (P.origin-q) v,dotProduct_add v (P.origin-q) v,orth,(dotProduct_comm v (P.origin-q)).trans orth,
    show dotProduct v v=a*a+b*b from round_plane_dot P a b a b]
  dsimp [a,b];linear_combination R^2*Real.sin_sq_add_cos_sq (s/R)

/-- Every point on the round circle is within 2R of its distinguished point,
uniformly over the orientation in the Cartesian supremum norm. -/
theorem material_round_diameter (P : MaterialRoundPlane) {R : ℝ} (pr : 0<R) (s : ℝ) :
    dist (roundParam P R s) (roundParam P R 0)≤2*R := by
  let w:=Real.cos (s/R) • P.u+Real.sin (s/R) • P.v
  have sq : dot w w=1 := by unfold w;rw [round_plane_dot];nlinarith only [Real.sin_sq_add_cos_sq (s/R)]
  have wle : ‖w‖≤1 := norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using sq)
  have ule : ‖P.u‖≤1 := norm_le_of_squareSum_one (by simpa only [squareSum,pow_two] using P.uu)
  have sub : roundParam P R s-roundParam P R 0=R • (w-P.u) := by
    simp [roundParam,meridianCircle,w,smul_sub,smul_add,smul_smul];abel
  rw [dist_eq_norm,sub,norm_smul,Real.norm_of_nonneg pr.le]
  nlinarith only [mul_le_mul_of_nonneg_left ((norm_sub_le w P.u).trans (add_le_add wle ule)) pr.le]

end
end Ericksen.Plane.Dilation
