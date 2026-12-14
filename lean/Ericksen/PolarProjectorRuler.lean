import Ericksen.DevelopedPressureSweep

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A source rotation pulls the polynomial material projector back by orthogonal
conjugation. A Cartesian germ of agreement at the evaluation point suffices. -/
theorem polar_projector_repose (d : V) (i : Fin 3) (U : Mat) (orth : U.transpose*U=1) (F G : V→V) (x : V)
    (diff : DifferentiableAt ℝ G (U.mulVec x)) (eq : F =ᶠ[𝓝 x] G ∘ U.mulVec) :
    materialProjectorStress d F i x=U.transpose*(materialProjectorStress d G i (U.mulVec x))*U := by
  have lin : DifferentiableAt ℝ U.mulVec x:=(Cartesian.linear U).differentiableAt
  have dg:=diff.comp x lin
  rw [(material_projector_force_germ d i eq).1.self_of_nhds]
  have strain : pullMetric (G ∘ U.mulVec) x=BlockStress.conjugate U.transpose (pullMetric G (U.mulVec x)):=by
    simp only [pullMetric,chartJac_eq dg,chartJac_eq diff,jac_comp G U.mulVec x diff lin,jac_linear,
      transpose_mul,BlockStress.conjugate,transpose_transpose,Matrix.mul_assoc]
  have unit : U.transpose.transpose*U.transpose=1:=by simpa using mul_eq_one_comm.mp orth
  rw [materialProjectorStress,strain,materialProjectorStress,principalProjector,BlockStress.adjugate_conj _ _ unit]
  simp [principalProjector,BlockStress.conjugate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,orth]

/-- The canonical log-cylinder label is the unique finite-time shell parametrization
of the oriented slab. Its similarity time stays bounded and its angular distance to
the selected pole is bounded by pi times the physical radius divided by twice the lower height. -/
theorem developed_slab_coordinates {l h e : ℝ} (pl : 0<l) (pole : e=0 ∨ e=Real.pi)
    (b r z t ω : ℝ) (p : 0<b*r) (thin : b*r≤1) (ax : z∈Icc l h) :
    let x:=polarPrismLabel b (Real.cos e) (t,r,z)
    |tubeLogPolar x 1|≤max |Real.log l| |Real.log (h+1)| ∧
      |(tubeShellLabel ω x).val.1-e|≤(Real.pi/(2*l))*(b*r) ∧
      Real.exp (tubeLogPolar x 1)*Real.sin (tubeShellLabel ω x).val.1=b*r := by
  intro x
  obtain ⟨s,T,tim,ang,_,sr,sz⟩:=polar_slab_coordinates pl pole (b*r) z t ω p thin ax
  obtain ⟨_,mem,xr,xz⟩:=tube_log_polar_data.2 x
  change _=Real.exp (Real.log (b*r)) at xr;rw [Real.exp_log p] at xr
  change _=Real.cos e*z at xz
  have trig (v w : ℝ) : (Real.exp v*Real.sin w)^2+(Real.exp v*Real.cos w)^2=Real.exp v^2:=by
    rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have a:=trig T s.val.1;rw [sr,sz] at a
  have c:=trig (tubeLogPolar x 1) (tubeLogPolar x 2);rw [xr,xz] at c
  have ex : Real.exp T=Real.exp (tubeLogPolar x 1):=(sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mp (a.symm.trans c)
  have co:=mul_left_cancel₀ (Real.exp_pos _).ne' (ex ▸ sz.trans xz.symm)
  have theta:=Real.injOn_cos ⟨s.property.1.1.le,s.property.1.2.le⟩ ⟨mem.1.le,mem.2.le⟩ co
  rw [theta] at ang
  exact ⟨Real.exp_injective ex ▸ tim,ang,xr⟩

/-- Cartesian directions in the rotating horizontal ruler are orthonormal. The
oriented axial vector becomes the physical pole after applying the source rotation. -/
theorem polar_prism_test_vectors (U : Mat) (orth : U.transpose*U=1) (t e : ℝ) (pole : e=0 ∨ e=Real.pi) :
    let n:=(angularSphereMap U orth (e,0)).val
    let Vt:=U.mulVec (tubeAngularUnit t);let R:=U.mulVec (tubeRadialUnit t)
    n=Real.cos e • U.mulVec (basisVector 2) ∧ dot n Vt=0 ∧ dot n R=0 ∧ ‖Vt‖≤1 ∧ ‖R‖≤1 := by
  intro n Vt R
  have polevec : n=Real.cos e • U.mulVec (basisVector 2):=by
    rcases pole with rfl|rfl <;>
      simp [n,angularSphereMap,regularShellMark,shellPoint,polarDirections,basisVector,funext_iff,mulVec,dotProduct,Fin.sum_univ_three]
  have isom (a b : V) : dot (U.mulVec a) (U.mulVec b)=dot a b:=by
    change dotProduct _ _=_;rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,orth,one_mulVec];rfl
  have hu (a : V) (u : dot a a=1) : ‖U.mulVec a‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,dot,pow_two] using (isom a a).trans u)
  have perp (a : V) (z : a 2=0) : dot n (U.mulVec a)=0:=by
    rw [polevec];change dotProduct (_ • _) _=_
    rw [smul_dotProduct,show dotProduct (U.mulVec (basisVector 2)) (U.mulVec a)=_ from isom _ _]
    simp [dot,basisVector,z]
  refine ⟨polevec,perp _ rfl,perp _ rfl,hu _ ?_,hu _ ?_⟩
  · simpa [dot,tubeAngularUnit,Fin.sum_univ_three,←sq] using Real.sin_sq_add_cos_sq t
  · simpa [dot,tubeRadialUnit,cyl,Fin.sum_univ_three,←sq] using Real.cos_sq_add_sin_sq t

end
end Ericksen.Plane.Dilation
