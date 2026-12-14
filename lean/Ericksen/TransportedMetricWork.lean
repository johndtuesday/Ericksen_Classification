import Ericksen.RotatingStrainGerm

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Remove the initial orthogonal basis from the moving-frame identity.
The resulting Cartesian tensor identity applies to all test directions. -/
theorem orbit_gram_pullback (g : Generator 0) (T : V → Mat) (x : V) (B : Mat) (ort : B.transpose*B=1)
    (fixed : orbitGramReading g T B x =ᶠ[𝓝 0] fun _=>orbitGramReading g T B x 0) :
    ∀ᶠ t in 𝓝 (0:ℝ),(rotationMatrix g t).transpose*T (act g t x)*rotationMatrix g t=T x := by
  have e0 : orbitRuler g B 0=B:=by ext i j;exact congrFun (rotation_zero g (B i)) j
  filter_upwards [fixed] with t h
  unfold orbitGramReading at h
  rw [act_zero,e0,(orbit_ruler_matrix g B ort t).1] at h
  have v:=congrArg (fun M : Mat=>B.transpose*M*B) h
  simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc,ort,mul_one,one_mul] at v
  simpa only [←Matrix.mul_assoc,ort,one_mul] using v

/-- Cartesian form of a bilinear tensor reading under the linear part of
a Euclidean flow. This identity does not require the tensor to be symmetric. -/
theorem rotated_tensor_reading (g : Generator 0) (t : ℝ) (T : Mat) (u v : V) :
    readTensor T (linearPart g t u) (linearPart g t v)=
      readTensor ((rotationMatrix g t).transpose*T*rotationMatrix g t) u v := by
  have read (M : Mat) (a b : V) : readTensor M a b=dotProduct a (M.mulVec b):=by
    simp only [readTensor,dotProduct,mulVec,Finset.mul_sum];congr 1;ext i;congr 1;ext j;ring
  rw [read,read,←matrix_action,←matrix_action,dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,dotProduct_comm]
  simp only [mulVec_mulVec,Matrix.mul_assoc]

/-- The Cartesian directional derivative of a strain evaluated on two
fixed vectors is the bilinear reading of the entrywise derivative. -/
theorem along_tensor_reading (T : V → Mat) (g : Generator 0) (x u v : V)
    (reg : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) x) :
    along g.field (fun y=>readTensor (T y) u v) x=readTensor (tensorDirection T x (g.field x)) u v := by
  have diff : DifferentiableAt ℝ (fun y=>readTensor (T y) u v) x:=by
    unfold readTensor;fun_prop (disch:=assumption)
  have rr : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) (act g 0 x):=by simpa only [act_zero] using reg
  have moved:=curve_tensor_derivative rr (act_time g 0 x) (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have base:=act_time g 0 x
  rw [act_zero] at base
  have df : DifferentiableAt ℝ (fun y=>readTensor (T y) u v) (act g 0 x):=by simpa only [act_zero] using diff
  have first:=df.hasFDerivAt.comp_hasDerivAt 0 (act_time g 0 x)
  simpa [along,act_zero,readTensor] using first.unique moved

/-- Constancy of the transported physical strain implies the local Killing
equation of the pullback metric, with all linear-velocity terms retained. -/
theorem orbit_strain_kills {F : V → V} (g : Generator 0) (x : V) (B : Mat) (ort : B.transpose*B=1)
    (reg : ContDiffAt ℝ 3 F x)
    (fixed : orbitGramReading g (pullMetric F) B x =ᶠ[𝓝 0] fun _=>orbitGramReading g (pullMetric F) B x 0) :
    Tilt.kills (Tilt.derivativeMetric F) g.field x := by
  let T:=pullMetric F
  have ent:=pullMetric_diff F (reg.of_le (by decide))
  have at0 : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) (act g 0 x):=by simpa only [act_zero] using ent
  have gram:=orbit_gram_pullback g T x B ort fixed
  intro u v
  have moved:=curve_tensor_derivative at0 (act_time g 0 x) (rotate_time g 0 u) (rotate_time g 0 v)
  have same : (fun t=>readTensor (T (act g t x)) (linearPart g t u) (linearPart g t v)) =ᶠ[𝓝 0] fun _=>readTensor (T x) u v :=
    gram.mono fun t h=>by dsimp only;rw [rotated_tensor_reading,h]
  have zero:=moved.unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq same)
  simp only [act_zero,rotation_zero] at zero
  have met (a b : V) : (fun y=>Tilt.derivativeMetric F y a b) =ᶠ[𝓝 x] fun y=>readTensor (T y) a b :=
    (reg.eventually (by norm_num)).mono fun y h=>(read_pull_metric (h.differentiableAt (by decide)) a b).symm
  have dg : fderiv ℝ g.field x=g.rotation:=by simpa using (similarity_field_derivative g x).fderiv
  have value (a b : V) : Tilt.derivativeMetric F x a b=readTensor (T x) a b:=(met a b).self_of_nhds
  rw [dg,value,value,show along g.field (fun y=>Tilt.derivativeMetric F y u v) x=along g.field (fun y=>readTensor (T y) u v) x from DFunLike.congr_fun (met u v).fderiv_eq _,along_tensor_reading T g x u v ent]
  exact zero

end
end Ericksen.Plane.Dilation
