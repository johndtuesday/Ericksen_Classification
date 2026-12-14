import Ericksen.PhysicalNetParallelSection
import Ericksen.FixedPhysicalTwist
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Plane.Dilation
noncomputable section

/-- A finite product of analytic scalar germs at the marked point vanishes
only if a fixed factor vanishes throughout a neighborhood of that point. -/
theorem net_fixed_zero_factor {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → V → ℝ) (p : V)
    (an : ∀ i∈s,AnalyticAt ℝ (g i) p) (van : ∀ᶠ x in 𝓝 p,∏ i∈s,g i x=0) :
    ∃ i∈s,∀ᶠ x in 𝓝 p,g i x=0 := by
  induction s using Finset.induction_on with
  | empty => simpa using van.self_of_nhds
  | @insert i s ne ih =>
    have a (j) (hj : j∈s) := an j (Finset.mem_insert_of_mem hj)
    have prod : AnalyticAt ℝ (fun x=>∏ j∈s,g j x) p := by
      clear ih van ne an
      induction s using Finset.induction_on with
      | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : V=>(1:ℝ)) p)
      | @insert k s hk ih =>
        simp only [Finset.prod_insert hk]
        exact (a k (Finset.mem_insert_self _ _)).mul (ih fun j hj=>a j (Finset.mem_insert_of_mem hj))
    obtain first | tail := pole_analytic_zero_factor (an i (Finset.mem_insert_self _ _)) prod
      (van.mono fun x hx=>by simpa [Finset.prod_insert ne] using hx)
    · exact ⟨i,Finset.mem_insert_self _ _,first⟩
    · obtain ⟨j,hj,h⟩:=ih a tail
      exact ⟨j,Finset.mem_insert_of_mem hj,h⟩

/-- Any point where a directed log-length derivative vanishes has a zero
in the six named entries p,r,q,u,s,v. -/
theorem net_zero_slot_of_uncoupled (L : Fin 3 → V → ℝ) (x : V)
    (h : ¬∀ i j,i≠j → netD L i (L j) x≠0) : ∃ k,netBends L x k=0 := by
  push_neg at h
  obtain ⟨i,j,ne,z⟩:=h
  fin_cases i <;> fin_cases j <;> simp_all [netBends,Fin.exists_fin_succ]

/-- Real analyticity of the physical lengths makes each actual directed
bend analytic at the same mark. -/
theorem net_bends_analytic_of_lengths {L : Fin 3 → V → ℝ} {p : V}
    (an : ∀ i,AnalyticAt ℝ (L i) p) (k : Fin 6) : AnalyticAt ℝ (fun x=>netBends L x k) p := by
  have ad (i j : Fin 3) : AnalyticAt ℝ (netD L i (L j)) p := by
    rw [funext (netD_eq L i (L j))]
    exact (an i).neg.rexp.mul (((ContinuousLinearMap.apply ℝ ℝ (basisVector i)).analyticAt _).comp (an j).fderiv)
  fin_cases k
  exact ad 2 1
  exact (ad 1 2).neg
  exact (ad 2 0).neg
  exact ad 0 2
  exact ad 1 0
  exact (ad 0 1).neg

/-- At least one of the six directed bends has a fixed label and is
identically zero on a neighborhood of the original physical mark. -/
theorem physical_net_fixed_zero_bend {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0)
    (net : physicalPrincipalNet f F J L) : ∃ k, ∀ᶠ x in 𝓝 F.base.coords,netBends L x k=0 := by
  have near : ∀ᶠ x in 𝓝 F.base.coords,∃ k,netBends L x k=0 := by
    filter_upwards [physical_principal_net_rebase net] with x reb
    obtain ⟨_,_,_,_,localNet⟩:=reb
    exact net_zero_slot_of_uncoupled L x (physical_net_not_fully_coupled pos inj lo hi localNet)
  have ord:=net_ratio_positive_of_order (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have an:=(physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  have bends:=net_bends_analytic_of_lengths an
  obtain ⟨k,_,zero⟩ := net_fixed_zero_factor Finset.univ (fun k x=>netBends L x k) F.base.coords
    (fun k _=>bends k) (near.mono fun x ⟨k,h⟩=>Finset.prod_eq_zero (Finset.mem_univ k) h)
  exact ⟨k,zero⟩
end
end Ericksen.OneTwist
