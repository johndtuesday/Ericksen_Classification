import Ericksen.PhysicalLevelDevelopment
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The three alternating director-work readings in any parameter map give
the physical twist multiplied by the signed Jacobian of the map. -/
theorem director_work_volume {Y M : V → V} {t : V} (sy : ContDiffAt ℝ 2 Y t)
    (dm : DifferentiableAt ℝ M (Y t)) :
    let β:=fun (i : Fin 3) (s : V)=>dot (M (Y s)) (pd i Y s)
    dot (M (Y t)) (directorCurl M (Y t))*(jac Y t).det=
      β 0 t*(pd 1 (β 2) t-pd 2 (β 1) t)+β 1 t*(pd 2 (β 0) t-pd 0 (β 2) t)+β 2 t*(pd 0 (β 1) t-pd 1 (β 0) t) := by
  intro β
  have rate:=pulled_director_curl sy dm
  change _=dot _ _*(_-_)+dot _ _*(_-_)+dot _ _*(_-_)
  rw [rate,rate,rate]
  generalize directorCurl M (Y t)=c
  simp [dot,Fin.sum_univ_three,Matrix.det_fin_three,jac,pd,cross_apply];ring

/-- The reference work covector u(dξ+A du) has twist u² times the eta
derivative of A in a volume-preserving development. -/
theorem material_director_twist {Y M : V → V} {t : V} {A : V → ℝ}
    (sy : ContDiffAt ℝ 2 Y t) (dm : DifferentiableAt ℝ M (Y t)) (da : DifferentiableAt ℝ A t)
    (det : (jac Y t).det=1)
    (work : ∀ᶠ y in 𝓝 t,dot (M (Y y)) (pd 0 Y y)=y 2 ∧ dot (M (Y y)) (pd 1 Y y)=0 ∧
      dot (M (Y y)) (pd 2 Y y)=y 2*A y) :
    dot (M (Y t)) (directorCurl M (Y t))=(t 2)^2*pd 1 A t := by
  let β:=fun (i : Fin 3) (s : V)=>dot (M (Y s)) (pd i Y s)
  have b0 : β 0 =ᶠ[𝓝 t] fun s=>s 2 := work.mono fun _ h=>h.1
  have b1 : β 1 =ᶠ[𝓝 t] fun _=>0 := work.mono fun _ h=>h.2.1
  have b2 : β 2 =ᶠ[𝓝 t] fun s=>s 2*A s := work.mono fun _ h=>h.2.2
  have eq:=director_work_volume sy dm
  change _=β 0 t*(_-_)+β 1 t*(_-_)+β 2 t*(_-_) at eq
  dsimp only at eq
  change _=β 0 t*(pd 1 (β 2) t-pd 2 (β 1) t)+β 1 t*(_-_)+β 2 t*(pd 0 (β 1) t-pd 1 (β 0) t) at eq
  rw [det,mul_one,b0.self_of_nhds,b1.self_of_nhds,zero_mul,add_zero,pd_congr b2,pd_congr b1,pd_congr b1,pd_congr b0] at eq
  have dp := (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt (x:=t)
  have prod := dp.mul da.hasFDerivAt
  have read : pd 1 (fun s : V=>s 2*A s) t=t 2*pd 1 A t := by
    have d : HasFDerivAt (fun s : V=>s 2*A s) _ t := prod
    unfold pd;rw [d.fderiv];simp [basisVector,ContinuousLinearMap.add_apply]
  rw [read] at eq
  have tangent : pd 1 (fun s : V=>s 2) t=0 := by change fderiv ℝ (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ) t _=0;simp [basisVector]
  rw [tangent] at eq
  simpa [pd,pow_two,mul_assoc] using eq

/-- The cofactor divergence law of the reference director in its actual
volume-preserving parameter map. The axial speed 1/u has zero xi derivative. -/
theorem material_director_divergence {Y M : V → V} {t : V} (sy : ContDiffAt ℝ 2 Y t)
    (dm : DifferentiableAt ℝ M (Y t))
    (col : ∀ᶠ s in 𝓝 t,(jac Y s).det=1 ∧ M (Y s)=(s 2)⁻¹ • pd 0 Y s) :
    vectorDiv M (Y t)=0 := by
  let q:=fun s : V=>(s 2)⁻¹ • basisVector (0 : Fin 3)
  have reg:=(sy.of_le (show (1:WithTop ℕ∞)≤2 by decide)).eventually (by decide)
  have eq : piolaFlux Y M =ᶠ[𝓝 t] q := by
    filter_upwards [col,reg] with s h ds
    change (chartJac Y s).adjugate.mulVec (M (Y s))=_
    rw [chartJac_eq (ds.differentiableAt (by decide)),h.2,Matrix.mulVec_smul,
      show pd 0 Y s=(jac Y s).mulVec (basisVector 0) from (mat_action ..).symm,
      Matrix.mulVec_mulVec,Matrix.adjugate_mul,h.1,one_smul,Matrix.one_mulVec]
  have de : vectorDiv (piolaFlux Y M) t=vectorDiv q t := by
    unfold vectorDiv;apply Finset.sum_congr rfl;intro i _
    exact DFunLike.congr_fun ((show (fun s=>piolaFlux Y M s i) =ᶠ[𝓝 t] fun s=>q s i from eq.mono fun _ h=>congrFun h i).fderiv_eq (𝕜:=ℝ)) _
  have div:=piola_divergence sy dm
  rw [de,chartJac_eq (sy.differentiableAt (by decide)),col.self_of_nhds.1,one_mul] at div
  rw [←div]
  have comp (i : Fin 3) : (fun s=>q s i)=fun s : V=>if i=0 then (s 2)⁻¹ else 0 := by
    funext s;by_cases h:i=0 <;> simp [q,basisVector,h]
  simp only [vectorDiv,Fin.sum_univ_three,comp]
  change pd 0 (fun s : V=>(s 2)⁻¹) t+pd 1 (fun _ : V=>(0:ℝ)) t+pd 2 (fun _ : V=>(0:ℝ)) t=0
  rw [level_profile_tangent (fun s=>s⁻¹) t (by decide : (0:Fin 3)≠2)];simp [pd]
end
end Ericksen.Variable
