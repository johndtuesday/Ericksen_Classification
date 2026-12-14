import Ericksen.ParallelPhysicalFrame
import Ericksen.FixedAxisTraceSplit
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The normalized development maps the fixed ruling to a fixed unit
vector and gives the two zero-curvature equations for its transverse frame. -/
theorem parallel_paired_readings {F D T n : V→V} {K B : V→ℝ} {x : V} {t : ℝ}
    (pt : 0<t) (dt : t≠1) (sf : ContDiffAt ℝ 3 F x) (st : ContDiffAt ℝ 2 T x)
    (sn : ContDiffAt ℝ 2 n x) (dk : DifferentiableAt ℝ K x)
    (g : ∀ᶠ z in 𝓝 x,gram ![D z,T z,n z] (fun _=>1) ∧ D z=D x ∧
      pullMetric F z=1+(t^2-1) • vecMulVec (n z) (n z))
    (br : ∀ᶠ z in 𝓝 x,bracket T n z=K z • T z-B z • n z) :
    along n K x= -(K x)^2 ∧ along T B x= -(B x)^2 := by
  let d:=D x
  have data : ∀ᶠ z in 𝓝 x, Function.Surjective (fderiv ℝ F z) ∧ (pullMetric F z).mulVec d= (1:ℝ) • d ∧ tr (pullMetric F z)=2+t^2:=by
    filter_upwards [g,sf.eventually (by decide)] with z ⟨gr,fix,met⟩ f
    have un : dot (n z) (n z)=1:=gr 2 2
    have eq : dot (n z) d=0:=by change dot (n z) (D x)=0;rw [←fix];exact gr 2 0
    refine ⟨LinearMap.surjective_of_injective (f:=(fderiv ℝ F z).toLinearMap) (normal_development_injective pt un (f.differentiableAt (by decide)) met),?_,?_⟩
    · rw [met,add_mulVec,one_mulVec,smul_mulVec_assoc,line_dyad_action,eq];simp
    · rw [met];change (∑ i : Fin 3,((1:Mat) i i+(t^2-1)*(n z i*n z i)))=_
      rw [Finset.sum_add_distrib,←Finset.mul_sum,show ∑ i,n z i*n z i=1 from un];simp;ring
  have split:=fixed_axis_translation (d:=d) (m:=1) (l:=2+t^2) sf (data.mono fun _ h=>h.1) (data.mono fun _ h=>h.2.1) (data.mono fun _ h=>h.2.2)
  let j:=axisJet d F x
  let U:=fun z=>fderiv ℝ F z (T z)
  let N:=fun z=>t⁻¹ • fderiv ℝ F z (n z)
  let E : Fin 3→V→V:=![fun _=>j,U,N]
  let e : Fin 3→V→V:=![fun _=>d,T,n]
  have J:=sf.fderiv_right (m:=2) (by decide)
  have sU : ContDiffAt ℝ 2 U x:=J.clm_apply st
  have sN : ContDiffAt ℝ 2 N x:=contDiffAt_const.smul (J.clm_apply sn)
  have sE (i) : ContDiffAt ℝ 2 (E i) x:=by fin_cases i <;> first | exact contDiffAt_const | exact sU | exact sN
  have se (i) : ContDiffAt ℝ 2 (e i) x:=by fin_cases i <;> first | exact contDiffAt_const | exact st | exact sn
  have gs : ∀ᶠ z in 𝓝 x,gram (fun i=>e i z) (fun _=>1):=by
    filter_upwards [g] with z h
    convert h.1 using 1
    funext i;fin_cases i <;> first | exact h.2.1.symm | rfl
  have gt : ∀ᶠ z in 𝓝 x,gram (fun i=>E i z) (fun _=>1):=by
    filter_upwards [g,split,sf.eventually (by decide)] with z ⟨gr,fix,met⟩ h f
    let dz:=fderiv ℝ F z
    have jd : j=dz (D z):=by rw [fix];exact h.1.symm
    have pair:=normal_developed_pair (f.differentiableAt (by decide)) met
    have orig (i l : Fin 3) : dot (![D z,T z,n z] i) (![D z,T z,n z] l)=if i=l then 1 else 0:=gr i l
    have g3:=cone_scaled_gram (r:=1) (t:=t) (R:=j) (U:=U z) (N:=dz (n z)) (by norm_num) pt
    simp only [inv_one,one_smul,one_pow] at g3
    have red (i l : Fin 3) : dot (dz (![D z,T z,n z] i)) (dz (![D z,T z,n z] l))=
        (if i=l then 1 else 0)+(t^2-1)*(if (2:Fin 3)=i then 1 else 0)*(if (2:Fin 3)=l then 1 else 0):=by
      rw [show dot (dz _) (dz _)=_ from pair _ _,orig i l,show dot (n z) _=_ from orig 2 i,show dot (n z) _=_ from orig 2 l]
    have gi : gram ![j,U z,N z] (fun _=>1):=by
      apply g3
      all_goals try rw [jd]
      all_goals first | simpa using red 0 0 | simpa using red 1 1 | simpa using red 2 2 | simpa using red 0 1 | simpa using red 0 2 | simpa using red 2 1
    convert gi using 1
    funext i;fin_cases i <;> rfl
  have first:=parallel_scaled_curvature (P:=id) (e:=e) (by norm_num : 0<(1:ℝ)) contDiffAt_id se (st.of_le (by decide)) (sn.of_le (by decide)) dk gs
    (Filter.Eventually.of_forall fun z=>fderiv_const_apply (c:=d) (𝕜:=ℝ) (x:=z))
    (Filter.Eventually.of_forall fun z=>by simp [Tilt.dir,e]) br
  have second:=parallel_scaled_curvature (P:=F) (e:=E) pt (sf.of_le (by decide)) sE (st.of_le (by decide)) (sn.of_le (by decide)) dk gt
    (Filter.Eventually.of_forall fun z=>fderiv_const_apply (c:=j) (𝕜:=ℝ) (x:=z))
    (Filter.Eventually.of_forall fun z=>⟨rfl,by change _=t • (t⁻¹ • _);rw [smul_smul,mul_inv_cancel₀ pt.ne',one_smul];rfl⟩) br
  simp only [one_pow,div_one] at first
  field_simp [pt.ne'] at second
  have neq : t^2≠1:=by intro h;apply dt;nlinarith
  have zero : along n K x+(K x)^2=0:=by
    apply (mul_eq_zero.mp (show (t^2-1)*(along n K x+(K x)^2)=0 by nlinarith only [second,congrArg (fun a : ℝ=>a*t^2) first])).resolve_left (sub_ne_zero.mpr neq)
  constructor <;> linarith

end
end Ericksen.Repeated
