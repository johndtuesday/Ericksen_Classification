import Ericksen.SphericalSpinFrame

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- In standard spin coordinates the translational bracket equations are precisely
the equations for rotations about one fixed point. -/
theorem canonical_rotation_center {u v w : V}
    (h₀ : crossProduct (basisVector 1) w-crossProduct (basisVector 2) v=u)
    (h₁ : crossProduct (basisVector 2) u-crossProduct (basisVector 0) w=v)
    (h₂ : crossProduct (basisVector 0) v-crossProduct (basisVector 1) u=w) :
    ∃ D : V, crossProduct D (basisVector 0)=u ∧
      crossProduct D (basisVector 1)=v ∧ crossProduct D (basisVector 2)=w := by
  have eqs {a b : V} (eq : a=b) : a 0=b 0 ∧ a 1=b 1 ∧ a 2=b 2 :=
    ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩
  obtain ⟨e00,e01,e02⟩:=eqs h₀
  obtain ⟨e10,e11,e12⟩:=eqs h₁
  obtain ⟨e20,e21,e22⟩:=eqs h₂
  refine ⟨![v 2,w 0,u 1],?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp (config := {decide := true}) [cross_apply,basisVector] at * <;> linarith

/-- A nonzero cyclic triple of Euclidean rigid generators has a single center
and a single oriented orthogonal identification of all three angular axes. -/
theorem simultaneous_rotation_center {P R S : KillingData}
    (h₀ : S.commutator R=P) (h₁ : P.commutator S=R) (h₂ : R.commutator P=S) :
    (P=0 ∧ R=0 ∧ S=0) ∨ ∃ (D : V) (Q : Mat), Q.transpose*Q=1 ∧ Q.det=1 ∧
      ∀ (i : Fin 3) (y : V), (![P,R,S] i).field y=crossProduct (Q.mulVec (basisVector i)) (y-D) := by
  have c₀ : crossProduct R.1 S.1=P.1:=congrArg Prod.fst h₀
  have c₁ : crossProduct S.1 P.1=R.1:=congrArg Prod.fst h₁
  have c₂ : crossProduct P.1 R.1=S.1:=congrArg Prod.fst h₂
  have t₀ : crossProduct R.1 S.2-crossProduct S.1 R.2=P.2:=congrArg Prod.snd h₀
  have t₁ : crossProduct S.1 P.2-crossProduct P.1 S.2=R.2:=congrArg Prod.snd h₁
  have t₂ : crossProduct P.1 R.2-crossProduct R.1 P.2=S.2:=congrArg Prod.snd h₂
  rcases cyclic_spin_frame c₀ c₁ c₂ with ⟨a,b,c⟩ | ⟨Q,orth,det,p,r,s⟩
  · left
    simp only [a,b,c,LinearMap.map_zero₂,sub_zero] at t₀ t₁ t₂
    exact ⟨Prod.ext a t₀.symm,Prod.ext b t₁.symm,Prod.ext c t₂.symm⟩
  right
  let F:=Q.transpose.mulVec
  have back (y : V) : Q.mulVec (F y)=y := by simp only [F,mulVec_mulVec,mul_eq_one_comm.mp orth,one_mulVec]
  have law {a b : Fin 3} {A B T : V}
      (e : crossProduct (Q.mulVec (basisVector a)) B-crossProduct (Q.mulVec (basisVector b)) A=T) :
      crossProduct (basisVector a) (F B)-crossProduct (basisVector b) (F A)=F T := by
    rw [←e,show F = Q.transpose.mulVec from rfl,mulVec_sub]
    have qt : Q.transpose.transpose*Q.transpose=1 := by rw [transpose_transpose,mul_eq_one_comm.mp orth]
    rw [←proper_cross_image _ qt (Q.det_transpose.trans det),←proper_cross_image _ qt (Q.det_transpose.trans det)]
    simp only [mulVec_mulVec,orth,one_mulVec,F]
  obtain ⟨d,d₀,d₁,d₂⟩:=canonical_rotation_center (law (a:=1) (b:=2) (by simpa only [r,s] using t₀))
    (law (a:=2) (b:=0) (by simpa only [s,p] using t₁)) (law (a:=0) (b:=1) (by simpa only [p,r] using t₂))
  refine ⟨Q.mulVec d,Q,orth,det,?_⟩
  have formula (i : Fin 3) (T : KillingData) (axis : Q.mulVec (basisVector i)=T.1)
      (cen : crossProduct d (basisVector i)=F T.2) (y : V) :
      T.field y=crossProduct (Q.mulVec (basisVector i)) (y-Q.mulVec d) := by
    have shift := congrArg Q.mulVec cen
    rw [←proper_cross_image Q orth det,back] at shift
    rw [KillingData.field,map_sub,←axis,←shift,←cross_anticomm (Q.mulVec (basisVector i)) (Q.mulVec d),sub_eq_add_neg]
  intro i y
  fin_cases i
  · exact formula 0 P p d₀ y
  · exact formula 1 R r d₁ y
  · exact formula 2 S s d₂ y
end
end Ericksen.Variable
