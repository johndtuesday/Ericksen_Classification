import Ericksen.InvariantPolynomialClosure
import Ericksen.TranslationShear
import Ericksen.MeridianLimits
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane
noncomputable section

/-- Two Cartesian vectors always admit a common unit normal, even when either is zero. -/
theorem common_unit_normal (a b : V) : ∃ v : V,dot v v=1 ∧ dot v a=0 ∧ dot v b=0 := by
  let A:=(axisForm a).toLinearMap.prod (axisForm b).toLinearMap
  have ni : ¬Function.Injective A := by
    intro inj
    have h:=LinearMap.finrank_le_finrank_of_injective inj
    change Module.finrank ℝ (Fin 3 → ℝ) ≤ Module.finrank ℝ (ℝ × ℝ) at h
    simpa using h
  obtain ⟨x,y,same,ne⟩:=Function.not_injective_iff.mp ni
  let u:=x-y
  have hu : u≠0:=sub_ne_zero.mpr ne
  have kill : A u=0:=by simp [u,map_sub,same]
  have ua : dot a u=0:=by rw [←axisForm_apply]; exact congrArg Prod.fst kill
  have ub : dot b u=0:=by rw [←axisForm_apply]; exact congrArg Prod.snd kill
  have pos : 0<dot u u:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun e=>hu (dotProduct_self_eq_zero.mp e.symm))
  let v:=(Real.sqrt (dot u u))⁻¹ • u
  refine ⟨v,?_,?_,?_⟩
  · change dotProduct (_ • u) (_ • u)=_
    rw [smul_dotProduct,dotProduct_smul]
    change (Real.sqrt (dot u u))⁻¹*((Real.sqrt (dot u u))⁻¹*dot u u)=1
    field_simp [Real.sqrt_ne_zero'.mpr pos]
  · change dotProduct (_ • u) a=0
    rw [smul_dotProduct,dotProduct_comm];simp [show dotProduct a u=0 from ua]
  · change dotProduct (_ • u) b=0
    rw [smul_dotProduct,dotProduct_comm];simp [show dotProduct b u=0 from ub]

/-- A homogeneous vector equation n″=P n′+q n preserves the orthogonal
complement of the initial two vectors along the entire segment, in either time direction. -/
theorem plane_normal_transport {n v : ℝ → V} {P q : ℝ → ℝ} (a b : ℝ) (e : V)
    (reg : ContinuousOn P (uIcc a b) ∧ ContinuousOn q (uIcc a b))
    (ode : ∀ t∈uIcc a b,HasDerivAt n (v t) t ∧ HasDerivAt v (P t • v t+q t • n t) t)
    (initial : dot e (n a)=0 ∧ dot e (v a)=0) : dot e (n b)=0 ∧ dot e (v b)=0 := by
  let h:=b-a
  let t:=fun s : ℝ=> a+h*s
  have dt (s) : HasDerivAt t h s:=by simpa [t,add_comm] using ((hasDerivAt_id s).const_mul h).const_add a
  have mem (s) (hs : s∈Icc (0:ℝ) 1) : t s∈uIcc a b :=by
    rcases le_total a b with le|le
    · rw [uIcc_of_le le];constructor <;> dsimp [t,h] <;> nlinarith [mul_nonneg (sub_nonneg.mpr le) hs.1,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hs.2)]
    · rw [uIcc_of_ge le];constructor <;> dsimp [t,h] <;> nlinarith [mul_nonneg (sub_nonneg.mpr le) hs.1,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hs.2)]
  let Y:=fun s : ℝ=>(![axisForm e (n (t s)),axisForm e (v (t s))] : Fin 2→ℝ)
  let C:=fun s : ℝ=>(!![0,h;h*q (t s),h*P (t s)] : Matrix (Fin 2) (Fin 2) ℝ)
  have ct : ContinuousOn t (Icc (0:ℝ) 1):=fun s _=>(dt s).continuousAt.continuousWithinAt
  have zs:=zero_linear_system Y C 0 1 (by norm_num) (by
    intro i j;fin_cases i <;> fin_cases j
    exact continuousOn_const
    exact continuousOn_const
    exact continuousOn_const.mul (reg.2.comp ct mem)
    exact continuousOn_const.mul (reg.1.comp ct mem)) (by
    intro s hs
    obtain ⟨dn,dv⟩:=ode _ (mem s hs)
    apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · have d:=((axisForm e).hasFDerivAt.comp_hasDerivAt _ dn).comp s (dt s)
      simpa [C,Y,Fin.sum_univ_two,smul_eq_mul,mul_comm] using d
    · have d:=((axisForm e).hasFDerivAt.comp_hasDerivAt _ dv).comp s (dt s)
      convert d using 1
      simp [C,Y,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul];ring)
    (by ext i;fin_cases i <;> simp [Y,t,initial.1,initial.2,axisForm_apply])
  constructor
  · simpa [Y,t,h,axisForm_apply] using congrFun zs 0
  · simpa [Y,t,h,axisForm_apply] using congrFun zs 1

/-- On an interval of planar leaves one fixed unit direction lies in every plane.
The initial derivative of the normal may vanish. -/
theorem planar_leaf_fixed_direction {n v : ℝ → V} {P q : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (conv : OrdConnected I) (mark : a∈I) (rp : ContinuousOn P I) (rq : ContinuousOn q I)
    (ode : ∀ t∈I,HasDerivAt n (v t) t ∧ HasDerivAt v (P t • v t+q t • n t) t) :
    ∃ e : V,dot e e=1 ∧ ∀ t∈I,dot e (n t)=0 := by
  obtain ⟨e,unit,first,second⟩:=common_unit_normal (n a) (v a)
  refine ⟨e,unit,fun t ht=>?_⟩
  have sub : uIcc a t ⊆ I:=conv.uIcc_subset mark ht
  exact (plane_normal_transport a t e ⟨rp.mono sub,rq.mono sub⟩ (fun s hs=>ode s (sub hs)) ⟨first,second⟩).1
end
end Ericksen.Repeated
