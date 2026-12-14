import Ericksen.PhysicalRadialMetricJet

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A fixed-frame strain entry is the dot product with that Cartesian column. -/
theorem rank_conjugate_column (B A : Mat) (i j : Fin 3) :
    BlockStress.conjugate B A i j=dot (B i) (A.mulVec (B j)) := by
  rw [conjugate_reading]
  simp [readTensor,dot,dotProduct,mulVec,Finset.mul_sum]
  congr 1;ext k;congr 1;ext m;ring

/-- At a regular adapted point a stationary radial column in one Cartesian
direction forces stationarity of the whole strain in that direction. The
basis is frozen when differentiating the three spectral invariants. -/
theorem rank_isospectral_tensor_jet (T : V → Mat) (x h : V) (B : Mat)
    (ort : B.transpose*B=1) (reg : ∀ i j,DifferentiableAt ℝ (fun y=>T y i j) x)
    (laws : ∀ᶠ y in 𝓝 x,(T y).transpose=T y ∧ (T y).trace=(T x).trace ∧
      (T y).adjugate.trace=(T x).adjugate.trace ∧ (T y).det=(T x).det)
    (column : (fderiv ℝ T x h).mulVec (B 0)=0)
    (g20 : BlockStress.conjugate B (T x) 2 0=0)
    (g10 : BlockStress.conjugate B (T x) 1 0≠0)
    (g12 : BlockStress.conjugate B (T x) 1 2≠0) : fderiv ℝ T x h=0 := by
  let path:=fun t : ℝ=>x+t • h
  let G:=fun t=>BlockStress.conjugate B (T (path t))
  let D:=fderiv ℝ T x h
  let Z:=BlockStress.conjugate B D
  have at0 : path 0=x:=by simp [path]
  have speed : HasDerivAt path h 0:=by simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const h).const_add x
  have jets (i j : Fin 3) : HasDerivAt (fun t=>G t i j) (Z i j) 0 := by
    have t:=curve_tensor_derivative (T:=T) (X:=path) (U:=fun _=>B i) (W:=fun _=>B j)
      (at0 ▸ reg) speed (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    simpa [G,Z,D,conjugate_reading,at0,rank_tensor_fderiv reg,readTensor] using t
  have sy {A : Mat} (sa : A.transpose=A) : (BlockStress.conjugate B A).transpose=BlockStress.conjugate B A:=by
    simp [BlockStress.conjugate,transpose_mul,sa,Matrix.mul_assoc]
  have inv (A : Mat) : (BlockStress.conjugate B A).adjugate.trace=A.adjugate.trace := by
    rw [BlockStress.adjugate_conj B A ort];exact OrbitPair.trace_orthogonal B _ ort
  have det (A : Mat) : (BlockStress.conjugate B A).det=A.det:=by
    have b:=congrArg Matrix.det ort
    simp only [det_mul,det_transpose,det_one] at b
    simp only [BlockStress.conjugate,det_mul,det_transpose]
    linear_combination A.det*b
  have near:=speed.continuousAt.tendsto
  rw [at0] at near
  have iso : ∀ᶠ t in 𝓝 (0:ℝ),(G t).transpose=G t ∧ (G t).trace=(G 0).trace ∧
      (G t).adjugate.trace=(G 0).adjugate.trace ∧ (G t).det=(G 0).det := by
    filter_upwards [near.eventually laws] with t ht
    dsimp only [G];rw [at0]; exact ⟨sy ht.1,(OrbitPair.trace_orthogonal B (T (path t)) ort).trans (ht.2.1.trans (OrbitPair.trace_orthogonal B (T x) ort).symm),
      by simpa only [inv] using ht.2.2.1,by simpa only [det] using ht.2.2.2⟩
  have symmetric (i j : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ),G t j i=G t i j:=
    iso.mono fun _ v=>congrFun (congrFun v.1 i) j
  have zrow (i : Fin 3) : Z 0 i=0:=by
    have a : Z 0 i=Z i 0:=(jets 0 i).unique ((jets i 0).congr_of_eventuallyEq (symmetric i 0))
    rw [a];change BlockStress.conjugate B D i 0=_
    rw [rank_conjugate_column,show D.mulVec (B 0)=0 from column];simp [dot]
  have zg : Z=0:=rank_isospectral_curve_stationary G Z 0 jets iso zrow
    (by rw [←(symmetric 0 2).self_of_nhds];simpa [G,at0] using g20)
    (by rw [←(symmetric 0 1).self_of_nhds];simpa [G,at0] using g10)
    (by simpa [G,at0] using g12)
  have undo:=congrArg (fun A : Mat=>B.transpose*A*B) zg
  change B.transpose*(B*D*B.transpose)*B=B.transpose*0*B at undo
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,ort,one_mul,Matrix.mul_assoc,ort,mul_one,mul_zero,zero_mul] at undo
  exact undo

end
end Ericksen.Plane.Dilation
