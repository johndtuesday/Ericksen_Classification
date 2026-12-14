import Ericksen.UniaxialShape
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Phase Ericksen.Plane
open private Ericksen.Plane.unit_square from Ericksen.MeridianLimits
noncomputable section

/-- A singular horizontal derivative with zero normal components has a unit
horizontal null direction, including at points where its whole block is zero. -/
theorem horizontal_shape_null {E : Fin 3 → V} (gr : gram E (fun _=>1)) (D : V →L[ℝ] V)
    (hz : dot (D (E 0)) (E 2)=0 ∧ dot (D (E 1)) (E 2)=0)
    (det : dot (D (E 0)) (E 0)*dot (D (E 1)) (E 1)-
      dot (D (E 0)) (E 1)*dot (D (E 1)) (E 0)=0) :
    ∃ v : V,dot v v=1 ∧ dot (E 2) v=0 ∧ D v=0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ:=fun i j=>dot (D (E j.castSucc)) (E i.castSucc)
  have zero : M.det=0 := by rw [Matrix.det_fin_two];dsimp [M];convert det using 1 <;> ring
  have ni : ¬Function.Injective M.mulVec := by
    intro hinj
    have h:=(Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    simpa [zero] using h
  obtain ⟨u,w,same,different⟩:=Function.not_injective_iff.mp ni
  let a:=u-w
  have an : a≠0:=sub_ne_zero.mpr different
  have ker : M.mulVec a=0:=by rw [show a=u-w from rfl,Matrix.mulVec_sub,same,sub_self]
  let v:=a 0 • E 0+a 1 • E 1
  have coord (i : Fin 3) : dotProduct v (E i)=a 0*(if (0:Fin 3)=i then 1 else 0)+a 1*(if (1:Fin 3)=i then 1 else 0) := by
    change dotProduct (_+_) _=_
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,show dotProduct (E 0) (E i)=_ from gr 0 i,
      show dotProduct (E 1) (E i)=_ from gr 1 i];rfl
  have vn : v≠0 := by
    intro h;apply an;funext i;fin_cases i
    · simpa +decide [h] using (coord 0).symm
    · simpa +decide [h] using (coord 1).symm
  have vp : dotProduct (E 2) v=0 := by rw [dotProduct_comm];simpa +decide using coord 2
  have dn : D v=0 := by
    apply (basis_tests gr (fun _=>one_ne_zero)).2
    intro j;change dotProduct (D (_+_)) (E j)=0
    rw [map_add,map_smul,map_smul,add_dotProduct,smul_dotProduct,smul_dotProduct]
    have test (k : Fin 2) := congrFun ker k
    fin_cases j
    · simpa [M,mulVec,dot,dotProduct,Fin.sum_univ_two,mul_comm,smul_eq_mul] using test 0
    · simpa [M,mulVec,dot,dotProduct,Fin.sum_univ_two,mul_comm,smul_eq_mul] using test 1
    · change a 0*dot (D (E 0)) (E 2)+a 1*dot (D (E 1)) (E 2)=0
      simp [hz.1,hz.2]
  refine ⟨unitDirection v,Ericksen.Plane.unit_square v vn,?_,?_⟩
  · change dotProduct (E 2) (_ • v)=0;rw [dotProduct_smul,vp,smul_zero]
  · simp [unitDirection,dn]

/-- Both conclusions of Lemma C.1 in the uniaxial Euclidean development.
The label has a nonzero normal derivative; a unit vector in the kernel of
its shape operator exists at every nearby point, including rank changes. -/
theorem uniaxial_regular_leaves {n F : V → V} {p : V → ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n z) (sf : ContDiffAt ℝ 3 F z)
    (data : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p z) :
    ∃ u : V → ℝ,∀ᶠ y in 𝓝 z,ContDiffAt ℝ 2 u y ∧ HasFDerivAt u (OneTwist.pressureLeafForm n p y) y ∧
      fderiv ℝ u y (n y)=Real.exp (p y) ∧ (∀ v : V,fderiv ℝ u y v=0 ↔ dot (n y) v=0) ∧
      ∃ v : V,dot v v=1 ∧ dot (n y) v=0 ∧ fderiv ℝ n y v=0 := by
  obtain ⟨u,lab⟩:=uniaxial_leaf_label pos distinct sn sf data bal
  obtain ⟨e,eq,se,gr⟩:=director_frame_germ sn (data.mono fun _ h=>h.1)
  have hq : t^2≠1:=by intro h;apply distinct;nlinarith [sq_nonneg (t-1),mul_self_pos.mpr (sub_ne_zero.mpr distinct)]
  have met:=data.mono fun _ h=>h.2
  rw [←eq] at met bal
  have S:=uniaxial_shape_determinant (sq_pos_of_pos pos) hq se sf gr met bal
  refine ⟨u,?_⟩
  filter_upwards [lab,S,gr] with y L shape g
  refine ⟨L.1,L.2.1,L.2.2.1,L.2.2.2,?_⟩
  rw [←eq]
  exact horizontal_shape_null g (fderiv ℝ (e 2) y) shape.2.2 shape.1
end
end Ericksen.Repeated
