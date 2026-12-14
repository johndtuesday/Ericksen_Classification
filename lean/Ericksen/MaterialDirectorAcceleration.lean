import Ericksen.MaterialDirectorWork
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- In the reference configuration the acceleration of the unit material
director is (A_xi - 1/u) times the gradient of the transported invariant.
The three component tests use only the measured work covector and Y_xi=u M. -/
theorem material_director_acceleration {Y M : V → V} {t : V} {A U : V → ℝ}
    (sy : ContDiffAt ℝ 2 Y t) (dm : DifferentiableAt ℝ M (Y t)) (du : DifferentiableAt ℝ U (Y t))
    (da : DifferentiableAt ℝ A t) (det : (jac Y t).det≠0) (pos : t 2≠0)
    (unit : ∀ᶠ x in 𝓝 (Y t),dot (M x) (M x)=1)
    (label : ∀ᶠ s in 𝓝 t,U (Y s)=s 2) (first : pd 0 Y t=t 2 • M (Y t))
    (work : ∀ᶠ y in 𝓝 t,dot (M (Y y)) (pd 0 Y y)=y 2 ∧ dot (M (Y y)) (pd 1 Y y)=0 ∧
      dot (M (Y y)) (pd 2 Y y)=y 2*A y) :
    fderiv ℝ M (Y t) (M (Y t))=(pd 0 A t-(t 2)⁻¹) • invariantGradient U (Y t) := by
  let β:=fun (i : Fin 3) (s : V)=>dot (M (Y s)) (pd i Y s)
  let acc:=fderiv ℝ M (Y t) (M (Y t))
  have b0 : β 0 =ᶠ[𝓝 t] fun s=>s 2 := work.mono fun _ h=>h.1
  have b1 : β 1 =ᶠ[𝓝 t] fun _=>0 := work.mono fun _ h=>h.2.1
  have b2 : β 2 =ᶠ[𝓝 t] fun s=>s 2*A s := work.mono fun _ h=>h.2.2
  have perp (v : V) : dot (fderiv ℝ M (Y t) v) (M (Y t))=0 := by
    have eq : (fun x=>dot (M x) (M x)) =ᶠ[𝓝 (Y t)] fun _=>(1:ℝ) := unit
    have d:=DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) v
    have e:=Ericksen.Tilt.dot_derivative (fun _=>v) M M dm dm
    change fderiv ℝ (fun x=>dot (M x) (M x)) (Y t) v=dot (fderiv ℝ M (Y t) v) (M (Y t))+dot (M (Y t)) (fderiv ℝ M (Y t) v) at e
    rw [show dot (M (Y t)) (fderiv ℝ M (Y t) v)=dot (fderiv ℝ M (Y t) v) (M (Y t)) by simp only [dot,mul_comm]] at e
    rw [fderiv_const] at d;change _=0 at d;linarith
  have read (i : Fin 3) : t 2*dot acc (pd i Y t)=pd 0 (β i) t-pd i (β 0) t := by
    have e:=pulled_director_curl sy dm 0 i
    rw [←director_curl_area,first,map_smul] at e
    change _=dotProduct (t 2 • acc) (pd i Y t)-dotProduct (fderiv ℝ M (Y t) (pd i Y t)) (t 2 • M (Y t)) at e
    rw [smul_dotProduct,dotProduct_smul,show dotProduct (fderiv ℝ M (Y t) (pd i Y t)) (M (Y t))=0 from perp _,smul_zero,sub_zero] at e
    exact e.symm
  let proj:V →L[ℝ] ℝ:=ContinuousLinearMap.proj 2
  have pr (i : Fin 3) : pd i (fun s : V=>s 2) t=basisVector i 2 := by change fderiv ℝ proj t _=_;rw [proj.fderiv];rfl
  have dz (i : Fin 3) : dot (invariantGradient U (Y t)) (pd i Y t)=basisVector i 2 := by
    have e:=pd_congr (f:=U ∘ Y) (g:=fun s : V=>s 2) label i
    rw [pr] at e
    change fderiv ℝ (U ∘ Y) t (basisVector i)=_ at e
    rw [fderiv_comp t du (sy.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,invariant_differential] at e
    exact e
  have prod : pd 0 (fun y : V=>y 2*A y) t=t 2*pd 0 A t := by
    have h : HasFDerivAt (fun s : V=>s 2*A s) _ t := proj.hasFDerivAt.mul da.hasFDerivAt
    unfold pd;rw [h.fderiv];simp [proj,basisVector,ContinuousLinearMap.add_apply]
  have c : ∀ i : Fin 3,dot acc (pd i Y t)=(pd 0 A t-(t 2)⁻¹)*basisVector i 2 := by
    intro i;fin_cases i
    · have e:=read 0
      simp [basisVector] at e ⊢;exact e.resolve_left pos
    · have e:=read 1
      rw [pd_congr b1,pd_congr b0,pr] at e;simp [pd,basisVector] at e ⊢
      exact e.resolve_left pos
    · have e:=read 2
      rw [pd_congr b2,pd_congr b0,pr,prod] at e
      simp [basisVector] at e ⊢;field_simp [pos];linarith
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [det_transpose] : (jac Y t).transpose.det≠0))))
  ext i;change dot (pd i Y t) acc=dot (pd i Y t) (_ • invariantGradient U (Y t))
  have swap (v h : V) : dot v h=dot h v := by simp only [dot,mul_comm]
  rw [swap _ acc,c,swap (pd i Y t)]
  change _=dotProduct (_ • _) _;rw [smul_dotProduct];exact congrArg (_ * ·) (dz i).symm
end
end Ericksen.Variable
