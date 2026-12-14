import Ericksen.RankOnePrincipalFrame
import Ericksen.UniaxialShapeKernel
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The equality of the two off-diagonal shape measurements in an
orthonormal leaf frame gives symmetry on every pair of tangent vectors. -/
theorem ruling_tangent_symmetry {e : Fin 3→V} (g : gram e (fun _=>1)) (A : V→L[ℝ]V)
    (mixed : dot (A (e 0)) (e 1)=dot (A (e 1)) (e 0)) (v w : V)
    (vn : dot v (e 2)=0) (wn : dot w (e 2)=0) : dot (A v) w=dot v (A w) := by
  have exp (z : V) (h : dot z (e 2)=0) : z=dot z (e 0) • e 0+dot z (e 1) • e 1 :=
    by simpa only [h,zero_smul,add_zero] using ruling_frame_expansion g z
  change dotProduct (A v) w=dotProduct v (A w)
  conv_lhs => rw [exp v vn];arg 2;rw [exp w wn]
  conv_rhs => rw [exp w wn];arg 1;rw [exp v vn]
  simp only [map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (e 0) (A (e 0)),dotProduct_comm (e 1) (A (e 1)),dotProduct_comm (e 1) (A (e 0)),dotProduct_comm (e 0) (A (e 1))]
  change dotProduct (A (e 0)) (e 1)=dotProduct (A (e 1)) (e 0) at mixed
  rw [mixed]

/-- The physical uniaxial metric and projector equilibrium supply tangential
symmetry and a unit null witness at every point of a neighborhood. The
witness is allowed to vary discontinuously and the rank may drop. -/
theorem uniaxial_principal_shape_data {n F : V→V} {p : V→ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n z) (sf : ContDiffAt ℝ 3 F z)
    (g : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p z) :
    ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧
      (∀ v w : V,dot v (n y)=0 → dot w (n y)=0 → dot (fderiv ℝ n y v) w=dot v (fderiv ℝ n y w)) ∧
      ∃ v : V,dot v v=1 ∧ dot v (n y)=0 ∧ fderiv ℝ n y v=0 := by
  obtain ⟨e,eq,se,gr⟩:=director_frame_germ sn (g.mono fun _ h=>h.1)
  have hq : t^2≠1:=by intro h;apply distinct;nlinarith [sq_nonneg (t-1),mul_self_pos.mpr (sub_ne_zero.mpr distinct)]
  rw [←eq] at g bal ⊢
  have shape:=uniaxial_shape_determinant (sq_pos_of_pos pos) hq se sf gr (g.mono fun _ h=>h.2) bal
  filter_upwards [gr,shape,g] with y G S h
  obtain ⟨v,vv,vn,vd⟩:=horizontal_shape_null G (fderiv ℝ (e 2) y) S.2.2 S.1
  exact ⟨h.1,ruling_tangent_symmetry G _ S.2.1,v,vv,(dotProduct_comm ..).trans vn,vd⟩

end
end Ericksen.Repeated
