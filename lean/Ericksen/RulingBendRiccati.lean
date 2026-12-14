import Ericksen.PhysicalRulingBend
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- If the rank-two normal projection multiplied by a covector is
symmetric in the two inputs, that covector vanishes. Contraction gives
twice the covector on the left and its projected value on the right. -/
theorem ruling_projected_covector_zero {D : V} (unit : dot D D=1) (a : V→L[ℝ]ℝ)
    (sym : ∀ u v : V,a u • (v-dot v D • D)=a v • (u-dot u D • D)) : ∀ w,a w=0 := by
  have proj (i : Fin 3) : dot (basisVector i) D=D i:=by fin_cases i <;> simp [basisVector,dot,Fin.sum_univ_three]
  have tr (w : V) : 2*a w=a w-dot w D*a D:=by
    have h (i : Fin 3):=congrFun (sym w (basisVector i)) i
    simp only [proj,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h
    have expand (v : V) : a v=∑ i : Fin 3,v i*a (basisVector i):=by
      conv_lhs => rw [←basis_sum v,map_sum]
      simp only [map_smul,smul_eq_mul]
    have con:=unit
    simp only [dot,Fin.sum_univ_three] at con
    conv_rhs => rw [expand w,expand D,Fin.sum_univ_three,Fin.sum_univ_three]
    have h0:=h 0;have h1:=h 1;have h2:=h 2
    simp [basisVector] at h0 h1 h2
    linear_combination h0+h1+h2+a w*con
  have zero:=tr D
  rw [unit,one_mul,sub_self] at zero
  intro w;have eq:=tr w; rw [show a D=0 by linarith only [zero],mul_zero,sub_zero] at eq;linarith

/-- Differentiating the full Cartesian ruling equation in fixed directions
and commuting the second derivative gives the scalar Riccati equation
db(w) = -b² times the physical Euclidean component of w along the ruling. -/
theorem ruling_bend_riccati {D : V→V} {b : V→ℝ} {x : V}
    (sd : ContDiffAt ℝ 2 D x) (db : DifferentiableAt ℝ b x) (unit : dot (D x) (D x)=1)
    (law : ∀ᶠ q in 𝓝 x,∀ w : V,fderiv ℝ D q w=b q • (w-dot w (D q) • D q)) :
    ∀ w : V,fderiv ℝ b x w= -(b x)^2*dot w (D x) := by
  let P (w : V) (q : V):=w-dot w (D q) • D q
  let U:=D x
  let J:=fderiv ℝ D x
  have dD:=sd.differentiableAt (by decide)
  have dJ:=(sd.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have second (v w : V) :
      fderiv ℝ (fderiv ℝ D) x v w=fderiv ℝ b x v • P w x+
        b x • (-(dot w (J v) • U+dot w U • J v)):=by
    let f (q : V):=axisForm w (D q)
    have df : DifferentiableAt ℝ f x:=(axisForm w).differentiableAt.comp x dD
    have read : fderiv ℝ f x v=dot w (J v):=by
      change fderiv ℝ (axisForm w ∘ D) x v=_
      rw [fderiv_comp x (axisForm w).differentiableAt dD,(axisForm w).fderiv,ContinuousLinearMap.comp_apply,axisForm_apply]
    have dP:= (hasFDerivAt_const w x).sub (df.hasFDerivAt.smul dD.hasFDerivAt)
    have dF:=db.hasFDerivAt.smul dP
    have eq : (fun q=>fderiv ℝ D q w) =ᶠ[𝓝 x] fun q=>b q • (w-f q • D q):=law.mono fun q h=>by simpa only [f,axisForm_apply] using h w
    have left : fderiv ℝ (fun q=>fderiv ℝ D q w) x v=fderiv ℝ (fderiv ℝ D) x v w:=by
      rw [fderiv_clm_apply dJ (differentiableAt_const w)];simp
    rw [←left,eq.fderiv_eq,dF.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,zero_sub,ContinuousLinearMap.neg_apply,read]
    change _+_ = _+_
    simp only [P,U,f,axisForm_apply,J,add_comm]
  let a : V→L[ℝ]ℝ:=fderiv ℝ b x+(b x)^2 • axisForm U
  have component (v w : V) : dot w (J v)=b x*(dot w v-dot v U*dot w U):=by
    rw [show J v=_ from law.self_of_nhds v]
    change dotProduct w (_ • (_-_))=_
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul];rfl
  have sym (v w : V) : a v • (w-dot w U • U)=a w • (v-dot v U • U):=by
    have comm:=sd.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w
    rw [second,second,component,component,show dot v w=dot w v from dotProduct_comm v w] at comm
    rw [show J v=b x • P v x from law.self_of_nhds v,show J w=b x • P w x from law.self_of_nhds w] at comm
    ext i
    have h:=congrFun comm i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at h
    change (fderiv ℝ b x v+(b x)^2*axisForm U v)*P w x i=(fderiv ℝ b x w+(b x)^2*axisForm U w)*P v x i
    rw [axisForm_apply,axisForm_apply,show dot U v=dot v U from dotProduct_comm U v,show dot U w=dot w U from dotProduct_comm U w]
    linear_combination h
  intro w
  have h:=ruling_projected_covector_zero unit a sym w
  change fderiv ℝ b x w+(b x)^2*axisForm U w=0 at h
  rw [axisForm_apply,show dot U w=dot w U from dotProduct_comm U w] at h
  change _= -(b x)^2*dot w U
  linarith only [h]

end
end Ericksen.Repeated
