import Ericksen.InversePatchEquilibrium

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Matrix

/-- Two orthogonal frames of the same ordered simple spectrum differ by column signs.
The signs are the diagonal entries of the transition matrix. -/
theorem spectral_column_signs {d : Vec 3} (inj : Function.Injective d) {A B : Mat}
    (ha : A.transpose*A=1) (hb : B.transpose*B=1)
    (spec : BlockStress.conjugate A (diagonal d)=BlockStress.conjugate B (diagonal d)) :
    let s := fun i => (A.transpose*B) i i
    (∀ i,s i*s i=1) ∧ ∀ k i,B k i=A k i*s i := by
  let D := diagonal d
  let Q := A.transpose*B
  let s := fun i => Q i i
  have comm : D*Q=Q*D := by
    have eq := congrArg (fun P : Mat => A.transpose*P*B) spec
    change A.transpose*(A*D*A.transpose)*B=A.transpose*(B*D*B.transpose)*B at eq
    simpa only [Q,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose A,ha,Matrix.one_mul,hb,Matrix.mul_one] using eq
  have diag : Q=diagonal s := by
    ext i j
    by_cases eq : i=j
    · subst j; simp [s]
    · have h := congrArg (fun P : Mat => P i j) comm
      change (diagonal d*Q) i j=(Q*diagonal d) i j at h
      rw [diagonal_mul,mul_diagonal] at h
      rw [diagonal_apply_ne _ eq]
      exact (mul_eq_zero.mp (show (d i-d j)*Q i j=0 by linarith only [h])).resolve_left (sub_ne_zero.mpr (inj.ne eq))
  have ab : A*Q=B := by rw [show A*Q=A*A.transpose*B from (Matrix.mul_assoc ..).symm,mul_eq_one_comm.mp ha,Matrix.one_mul]
  have ort : Q.transpose*Q=1 := by
    simp only [Q,transpose_mul,transpose_transpose,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc B.transpose A A.transpose,mul_eq_one_comm.mp ha,Matrix.mul_one,hb]
  rw [diag,diagonal_transpose,diagonal_mul_diagonal] at ort
  constructor
  · intro i; simpa [s] using congrArg (fun P : Mat => P i i) ort
  · intro k i; change B k i=A k i*s i
    rw [diag] at ab; simpa only [mul_diagonal] using congrArg (fun P : Mat => P k i) ab.symm

/-- The signs of a continuous pair of ordered principal frames are constant on
a neighborhood of the comparison point. Independent sign choices around a full
circle are allowed. -/
theorem spectral_column_sign_germ {d : Vec 3} (inj : Function.Injective d) {A B : V → Mat} {x : V}
    (ca : ∀ i j,ContinuousAt (fun z => A z i j) x) (cb : ∀ i j,ContinuousAt (fun z => B z i j) x)
    (spec : ∀ᶠ z in 𝓝 x,(A z).transpose*A z=1 ∧ (B z).transpose*B z=1 ∧
      BlockStress.conjugate (A z) (diagonal d)=BlockStress.conjugate (B z) (diagonal d)) :
    ∃ s : Vec 3,(∀ i,‖s i‖=1) ∧ ∀ᶠ z in 𝓝 x,∀ k i,B z k i=A z k i*s i := by
  let q (z : V) (i : Fin 3) := ((A z).transpose*B z) i i
  have data : ∀ᶠ z in 𝓝 x,(∀ i,q z i*q z i=1) ∧ ∀ k i,B z k i=A z k i*q z i :=
    spec.mono fun _ h => spectral_column_signs inj h.1 h.2.1 h.2.2
  have choices (z i) (h : q z i*q z i=1) : q z i=1 ∨ q z i= -1 := by
    rcases mul_eq_zero.mp (show (q z i-1)*(q z i+1)=0 by nlinarith only [h]) with h|h
    · left; linarith
    · right; linarith
  have sign (i) := choices x i (data.self_of_nhds.1 i)
  have stable (i) : ∀ᶠ z in 𝓝 x,q z i=q x i := by
    have ct : ContinuousAt (fun z => q z i) x := by
      change ContinuousAt (fun z => ∑ j,A z j i*B z j i) x
      fun_prop (disch := first | exact ca _ _ | exact cb _ _)
    rcases sign i with e|e
    · have hp : 0<q x i := by rw [e]; norm_num
      filter_upwards [continuousAt_const.eventually_lt ct hp,data] with z hz h
      rcases choices z i (h.1 i) with j|j <;> linarith
    · have hn : q x i<0 := by rw [e]; norm_num
      filter_upwards [ct.eventually_lt continuousAt_const hn,data] with z hz h
      rcases choices z i (h.1 i) with j|j <;> linarith
  refine ⟨q x,fun i => ?_,?_⟩
  · rcases sign i with h|h <;> simp [h]
  · filter_upwards [Filter.eventually_all.mpr stable,data] with z same h
    exact fun k i => (h.2 k i).trans (by rw [same i])

end
end Ericksen.Plane
