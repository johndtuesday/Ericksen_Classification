import Ericksen.AxialKillingDirection
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
noncomputable section

/-- With a nonzero first spin, the commuting field decomposes into a
multiple of the first field and a translation along its spin. If the
two values are independent at one point the translation is nonzero. -/
theorem independent_axis_decomposition {P Q : KillingData} {y : V}
    (spin : P.1≠0) (comm : P.commutator Q=0) (ind : crossProduct (P.field y) (Q.field y)≠0) :
    ∃ c d : ℝ,d≠0 ∧ Q.1=c • P.1 ∧ ∀ x,Q.field x=c • P.field x+d • P.1 := by
  have parallel {v : V} (h : crossProduct P.1 v=0) : ∃ a : ℝ,v=a • P.1:=by
    by_contra! no
    exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' spin).2 fun a e=>no a e.symm)) h
  have ang : crossProduct Q.1 P.1=0:=congrArg Prod.fst comm
  obtain ⟨c,hc⟩:=parallel (v:=Q.1) (by rw [←cross_anticomm Q.1 P.1,ang,neg_zero])
  have drift : crossProduct Q.1 P.2-crossProduct P.1 Q.2=0:=congrArg Prod.snd comm
  rw [hc,map_smul,LinearMap.smul_apply] at drift
  obtain ⟨d,hd⟩:=parallel (v:=Q.2-c • P.2) (by rw [map_sub,map_smul,←sub_eq_zero.mp drift,sub_self])
  have fld (x : V) : Q.field x=c • P.field x+d • P.1:=by
    rw [←hd];simp [KillingData.field,hc,LinearMap.smul_apply,smul_add]
  refine ⟨c,d,?_,hc,fld⟩
  intro e;apply ind;rw [fld,e,zero_smul,add_zero,map_smul,cross_self,smul_zero]

/-- The gradients of the three reference Gram entries have one common
vector factor. Their constant coefficients satisfy the rank-one identity.
The formulas also cover a pair of translations. -/
theorem commuting_gram_slopes {P Q : KillingData} {y : V} (comm : P.commutator Q=0)
    (ind : crossProduct (P.field y) (Q.field y)≠0) :
    ∃ L M N : ℝ,L*N=M^2 ∧ ∀ x,
      let a:=P.field x;let b:=Q.field x;let n:=crossProduct a b
      crossProduct a P.1=L • n ∧ crossProduct a Q.1=M • n ∧
        crossProduct b P.1=M • n ∧ crossProduct b Q.1=N • n := by
  have one (A B : KillingData) (s : A.1≠0) (c : A.commutator B=0) (i : crossProduct (A.field y) (B.field y)≠0) :
      ∃ L M N : ℝ,L*N=M^2 ∧ ∀ x,
        let a:=A.field x;let b:=B.field x;let n:=crossProduct a b
        crossProduct a A.1=L • n ∧ crossProduct a B.1=M • n ∧ crossProduct b A.1=M • n ∧ crossProduct b B.1=N • n := by
    obtain ⟨k,d,nd,spin,fld⟩:=independent_axis_decomposition s c i
    refine ⟨1/d,k/d,k*k/d,by ring,fun x=>?_⟩
    dsimp only
    rw [fld,spin];simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,zero_add,add_zero,smul_smul]
    field_simp [nd]
  by_cases p : P.1≠0
  · exact one P Q p comm ind
  by_cases q : Q.1≠0
  · have rev : Q.commutator P=0:=by
      apply Prod.ext
      · change crossProduct P.1 Q.1=0
        rw [←cross_anticomm Q.1 P.1,(show crossProduct Q.1 P.1=0 from congrArg Prod.fst comm),neg_zero]
      · exact sub_eq_zero.mpr (sub_eq_zero.mp (show crossProduct Q.1 P.2-crossProduct P.1 Q.2=0 from congrArg Prod.snd comm)).symm
    obtain ⟨L,M,N,h,rows⟩:=one Q P q rev (by rwa [←cross_anticomm (P.field y) (Q.field y),neg_ne_zero])
    refine ⟨-N,-M,-L,by nlinarith,fun x=>?_⟩
    have r:=rows x;dsimp only at r ⊢
    have swap : crossProduct (Q.field x) (P.field x)= -crossProduct (P.field x) (Q.field x):=(neg_eq_iff_eq_neg.mp (cross_anticomm (Q.field x) (P.field x)))
    simpa only [swap,smul_neg,neg_smul] using And.intro r.2.2.2 (And.intro r.2.2.1 (And.intro r.2.1 r.1))
  · exact ⟨0,0,0,by norm_num,by simp [not_ne_iff.mp p,not_ne_iff.mp q]⟩
end
end Ericksen.Variable
