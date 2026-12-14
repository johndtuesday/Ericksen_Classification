import Ericksen.MovingRadialColumn

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- On a regular ray, the affine spherical pressure laws force the
strain derivative in both angular directions to annihilate its radial vector. -/
theorem rank_angular_strain_stationary {F : V → V} (p q x : V) (L K : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed (pullMetric F) p x)
    (reg : ContDiffAt ℝ 3 F x)
    (eu : ∀ᶠ z in 𝓝 x,fderiv ℝ F z (z-p)=F z-q)
    (po : materialSpherePoisson F p q (2*L) x)
    (good : (coneReading (pullMetric F) p x,(coneSpeed (pullMetric F) p x)^2)∈regularRankValues L K)
    (vol : (pullMetric F x).det=1) (tr : (pullMetric F x).trace=L) (inv : (pullMetric F x).adjugate.trace=K)
    (sys : regularFrameSystem (pullMetric F) p (coneRadius p x) (coneFrame (pullMetric F) p x) L K (2*L) (2*K)) :
    let T:=pullMetric F;let B:=coneFrame T p x
    ∀ i,(fderiv ℝ T x (sphereField T p i x)).mulVec (B 0)=0 := by
  intro T B
  let G:=materialSphereGram T p x
  let u:=coneReading T p;let v:=coneSpeed T p
  let X:=sphereField T p;let c:=sphereConnection T p
  have R:=cone_pull_metric_regular reg
  have sym : (T x).transpose=T x:=by ext;exact pullMetric_symmetric ..
  have ort: B.transpose*B=1:=(cone_frame_orthogonal T p x hr hv).1
  have sg := (orthogonal_gram_data (T:=T x) sym vol ort).1
  have flip (i j : Fin 3) : G j i=G i j:=congrFun (congrFun sg i) j
  obtain ⟨a,b,_,g10,g20,gt,rad⟩:=rank_rates_as_entries T p x L K hr hv R good sym vol tr inv sys
  obtain ⟨u0,u1⟩:=sphere_reading_rates p q x hr hv reg eu
  obtain ⟨c0,c1⟩:=physical_sphere_connection p q x (2*L) hr hv reg eu po
  change along (X 0) v x=2*(G 1 1-u x) at a
  change along (X 1) v x=2*G 1 2 at b
  change along (X 1) v x=v x*c 0 x at c0
  change along (X 0) v x=2*L-6*u x-v x*c 1 x at c1
  have sum : G 0 0+G 1 1+G 2 2=L:=by simpa [Matrix.trace,Fin.sum_univ_three] using gt
  have beta : v x*c 1 x=2*(G 2 2-u x):=by
    change G 0 0=u x at rad
    rw [rad] at sum;linarith
  have alpha : v x*c 0 x=2*G 1 2:=c0.symm.trans b
  have g01 : G 0 1=v x/2:=(flip 1 0).trans g10
  have g02 : G 0 2=0:=(flip 2 0).trans g20
  have col (i : Fin 2) :=rank_angular_column_rule T p x hr hv R i
  intro i
  fin_cases i
  · have h:=col 0
    dsimp only at h
    change _+(T x).mulVec (B 1)=u x • B 1+along (X 0) u x • B 0+
      (1/2 : ℝ) • (v x • (-B 0+c 0 x • B 2)+along (X 0) v x • B 1) at h
    have exp:=rank_column_expansion (T x) B ort 1
    change _=G 0 1 • B 0+G 1 1 • B 1+G 2 1 • B 2 at exp
    rw [exp,g01,flip 1 2,u0,a] at h
    ext j
    have eq:=congrFun h j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at eq
    change ((fderiv ℝ T x (sphereField T p 0 x)).mulVec (coneFrame T p x 0)) j=0
    linear_combination eq+B 2 j/2*alpha
  · have h:=col 1
    dsimp only at h
    change _+(T x).mulVec (B 2)=u x • B 2+along (X 1) u x • B 0+
      (1/2 : ℝ) • (v x • ((if (1:Fin 2)=0 then -B 0 else 0)+c 1 x • B 2)+along (X 1) v x • B 1) at h
    have exp:=rank_column_expansion (T x) B ort 2
    change _=G 0 2 • B 0+G 1 2 • B 1+G 2 2 • B 2 at exp
    rw [exp,g02,u1,b] at h
    simp only [show (1:Fin 2)≠0 by decide,if_false,zero_smul,add_zero,zero_add] at h
    ext j
    have eq:=congrFun h j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
    change ((fderiv ℝ T x (sphereField T p 1 x)).mulVec (coneFrame T p x 0)) j=0
    linear_combination eq+B 2 j/2*beta

end
end Ericksen.Plane.Dilation
