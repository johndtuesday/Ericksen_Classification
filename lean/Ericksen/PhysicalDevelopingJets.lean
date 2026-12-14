import Ericksen.DevelopingJetConnection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The position and each column of the augmented linear system in the
principal chart. The right-hand side uses the original direction v. -/
theorem developing_system_apply (g : Fin 3 → Fin 3 → V → ℝ) (x v : V) (u : V × (Fin 3 → V)) :
    developingSystem g (x,v) u=(∑ i,v i • u.2 i,fun j=>∑ i,v i • ∑ k,developingGamma g i j k x • u.2 k) := by
  apply Prod.ext
  · simp [developingSystem,ContinuousLinearMap.sum_apply,jetPositionStep,jetColumnStep,Fin.sum_univ_three]
  · funext j
    fin_cases j <;> simp [developingSystem,ContinuousLinearMap.sum_apply,jetPositionStep,jetColumnStep,
      Fin.sum_univ_three,smul_add,smul_smul]

/-- The actual augmented developing jet satisfies the linear system in every
tangent direction on a neighborhood of the mark. -/
theorem measured_developing_jet_law {g : Fin 3 → Fin 3 → V → ℝ} {D : V → V}
    (nz : ∀ i x,g i i x≠0) (diag : ∀ i j x,i≠j → g i j x=0)
    (germ : ∀ᶠ x in 𝓝 0,ContDiffAt ℝ ∞ D x ∧ ∀ i j,metricEntry D i j x=g i j x) :
    ∀ᶠ x in 𝓝 0,DifferentiableAt ℝ (developingJet D) x ∧ ∀ v,
      fderiv ℝ (developingJet D) x v=developingSystem g (x,v) (developingJet D x) := by
  filter_upwards [eventually_eventually_nhds.mpr germ] with x hx
  have smooth:=hx.self_of_nhds.1
  have fd:=smooth.differentiableAt (by decide : (1 : WithTop ℕ∞)≤∞)
  have col (i : Fin 3):= (pd_smooth smooth i).differentiableAt (by decide : (1 : WithTop ℕ∞)≤∞)
  have jet:=(fd.hasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i=>(col i).hasFDerivAt))
  refine ⟨jet.differentiableAt,fun v=>?_⟩
  refine (DFunLike.congr_fun jet.fderiv v).trans ?_
  rw [developing_system_apply]
  have reading (H : V → V) : fderiv ℝ H x v=∑ i,v i • pd i H x := by
    exact (congrArg (fderiv ℝ H x) (basis_sum v).symm).trans (by simp only [map_sum,map_smul,pd])
  apply Prod.ext
  · exact reading D
  · funext j;change fderiv ℝ (pd j D) x v=∑ i,v i • ∑ k,developingGamma g i j k x • pd k D x
    rw [reading]
    apply Finset.sum_congr rfl;intro i _
    rw [developing_second_derivative smooth (fun i=>nz i x) (fun i j=>diag i j x) (hx.mono fun _ h=>h.2) i j]
end
end Ericksen.OneTwist
