import Ericksen.MaterialCartesianRates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- A fixed Cartesian ruler D applied to the three material principal vectors.
The entries of D stay constant throughout the reconstructed germ. -/
def inMaterialRuler (D : Mat) : RulerData →L[ℝ] MaterialFrameData :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi (fun i =>
    (Cartesian.linear D).comp ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)))))

/-- Orthogonality in the row convention agrees with the physical Gram equations. -/
theorem gram_unit_matrix (A : Mat) : gram A (fun _ => 1) ↔ A*A.transpose=1 := by
  constructor
  · intro h; ext i j; simpa only [mul_apply,transpose_apply,one_apply] using h i j
  · intro h i j; simpa only [mul_apply,transpose_apply,one_apply] using congrArg (fun N : Mat => N i j) h

/-- An orthonormal change of material ruler preserves the principal Gram matrix. -/
theorem material_ruler_orthogonal {D : Mat} (ort : gram D (fun _ => 1)) (X : RulerData)
    (unit : gram X.2.2.1 (fun _ => 1)) : gram ((inMaterialRuler D X).2) (fun _ => 1) := by
  let A : Mat := X.2.2.1
  have eq : ((inMaterialRuler D X).2 : Mat)=A*D.transpose := by
    ext i j
    change (Cartesian.linear D (A i)) j=_
    rw [Cartesian.linear_apply]; change ∑ n,D j n*A i n=∑ n,A i n*D j n
    simp only [mul_comm]
  rw [gram_unit_matrix,eq,transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc D.transpose D,
    mul_eq_one_comm.mp ((gram_unit_matrix D).1 ort),one_mul]
  exact (gram_unit_matrix A).1 unit

/-- Constant orthogonal or nonorthogonal coordinate readings commute with the
material connection along each principal director. -/
theorem material_ruler_rate (d : V) (D : Mat) (X : RulerData) (i : Fin 3) :
    inMaterialRuler D (directorRate d i X)=materialDirectorRate d i (inMaterialRuler D X) := by
  refine Prod.ext rfl ?_; funext j
  change Cartesian.linear D (frameRate (fun _ => 1) (brackets X.1) X.2.2.1 i j)=_
  have eq : frameRate (fun _ => 1) (brackets X.1) X.2.2.1 i j =
      ∑ k,gamma (fun _ => 1) (brackets X.1) i j k • X.2.2.1 k := by
    ext a; simp [frameRate,Finset.sum_apply]
  rw [eq,map_sum]; simp only [map_smul]
  funext a; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; rfl

/-- Spatial representatives of the three fixed material Cartesian directions. -/
def materialInputs (D : Mat) (T : V → RulerData) (a : Fin 3) (y : V) : V :=
  ∑ i,(inMaterialRuler D (T y)).2 i a • (T y).2.1 i

/-- The direction indexed by a fixed ruler coordinate acts on the state and
rotated material frame by the material Cartesian field. -/
theorem material_input_rate (d : V) (D : Mat) (T : V → RulerData) {y : V}
    (unit : ∀ i,d i≠0) (law : spatialLaw (cartesianRate d) T y) (gr : gram (T y).2.1 d) (a : Fin 3) :
    fderiv ℝ (inMaterialRuler D ∘ T) y (materialInputs D T a y)=
      materialRate d a (inMaterialRuler D (T y)) := by
  rw [((inMaterialRuler D).hasFDerivAt.comp y (derivative_of_spatialLaw law)).fderiv,
    ContinuousLinearMap.comp_apply,materialInputs,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [map_smul,cartesianDifferential_director d unit _ gr,material_ruler_rate]

/-- Orthogonality of the material columns recovers each spatial principal
director by taking the indicated combination of Cartesian input directions. -/
theorem material_input_expansion (D : Mat) (T : V → RulerData) (y : V)
    (gr : gram (inMaterialRuler D (T y)).2 (fun _ => 1)) (i : Fin 3) :
    ∑ a,(inMaterialRuler D (T y)).2 i a • materialInputs D T a y=(T y).2.1 i := by
  simp only [materialInputs,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,gr i _]
  simp [ite_smul]

/-- Local Cartesian differential law, both rulers' Gram matrices and the
selected second and third state slots hold for every actual based frame. -/
theorem physical_ruler_laws {d : V} (f : BasedFrame d) {r : ℝ} (hr : 0<r)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    ∀ᶠ y in 𝓝 (0:V), let T := radiusRulers f r
      spatialLaw (cartesianRate d) T y ∧ gram (T y).2.1 d ∧ gram (T y).2.2.1 (fun _ => 1) ∧
      selectedRotationJets d (T y).1 := by
  obtain ⟨P,b,sub,sp,h⟩ := f.system pos inj
  have pull : Tendsto (undilate f.point r) (𝓝 0) (𝓝 f.point) := by
    simpa [undilate] using ((continuous_const.add (continuous_const.smul continuous_id) :
      Continuous (fun z : V => f.point+r • z)).continuousAt (x:=0)).tendsto
  filter_upwards [(radius_ruler_mark f hr pos inj).2.2,pull.eventually (h.op.mem_nhds b)] with y law hy
  have g := chart_grams _ d pos _ (sub hy) (sp _ hy).1 (sp _ hy).2
  exact ⟨law,g.1,g.2,actual_selected_rotation_jets h hy _⟩

/-- The auxiliary Cartesian initial datum is exactly the signed physical frame
at the actual normalized rotation mark, in the ruler fixed at that mark. -/
theorem physical_material_initial {d : V} (f : BasedFrame d) (s t : Generator 0) {r : ℝ}
    (hr : 0<r) (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t) :
    inMaterialRuler (physicalDirections f s r) (radiusRulers f r 0)=
        materialInitial (dot s.spin s.spin) (normMark f t r) := by
  refine Prod.ext (radius_ruler_mark f hr pos inj).1 ?_; funext i a
  change Cartesian.linear (physicalDirections f s r) ((radiusRulers f r 0).2.2.1 i) a=_
  rw [Cartesian.linear_apply]
  change dotProduct (physicalDirections f s r a) ((radiusRulers f r 0).2.2.1 i)=_
  rw [dotProduct_comm]
  exact (material_basis_reading f s t hr pos inj push a i).symm

end
end Ericksen.Plane.CylinderModes
