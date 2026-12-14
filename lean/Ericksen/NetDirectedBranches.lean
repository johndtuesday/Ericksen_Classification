import Ericksen.NetLabelGerms
namespace Ericksen.OneTwist
open Ericksen.Plane.Dilation Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Compatibility Ericksen.Plane
noncomputable section

/-- Specify the ordered pair that will occupy canonical slots 2 and 0. -/
theorem net_label_pair {i j : Fin 3} (ne : i≠j) : ∃ σ : Equiv.Perm (Fin 3),σ 2=i ∧ σ 0=j := by
  classical
  let a:=Equiv.swap (2:Fin 3) i
  have h : a.symm j≠2 :=by
    intro e;apply ne;rw [←a.apply_symm_apply j,e];simp [a]
  refine ⟨(Equiv.swap 0 (a.symm j)).trans a,?_,?_⟩
  · change a ((Equiv.swap 0 (a.symm j)) 2)=i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) h.symm];simp [a]
  · simp

/-- Any two off-diagonal rates with a common differentiation direction can be
placed in slots q and p with their specified order. -/
theorem net_label_triple {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ σ : Equiv.Perm (Fin 3),σ 2=i ∧ σ 0=j ∧ σ 1=k := by
  obtain ⟨σ,hi,hj⟩:=net_label_pair ij
  obtain ⟨t,ht⟩:=σ.surjective k
  fin_cases t
  · exact (jk (hj.symm.trans ht)).elim
  · exact ⟨σ,hi,hj,ht⟩
  · exact (ik (hi.symm.trans ht)).elim

/-- A fixed zero bend identifies a fixed off-diagonal directed rate. -/
theorem net_zero_rate_of_zero_bend {L : Fin 3 → V → ℝ} {x : V}
    (h : ∃ k,∀ᶠ z in 𝓝 x, netBends L z k=0) : ∃ i j,i≠j ∧ netZeroRate L x i j := by
  obtain ⟨k,h⟩:=h
  fin_cases k
  · exact ⟨2,1,by decide,h⟩
  · exact ⟨1,2,by decide,h.mono fun _ e=>neg_eq_zero.mp e⟩
  · exact ⟨2,0,by decide,h.mono fun _ e=>neg_eq_zero.mp e⟩
  · exact ⟨0,2,by decide,h⟩
  · exact ⟨1,0,by decide,h⟩
  · exact ⟨0,1,by decide,h.mono fun _ e=>neg_eq_zero.mp e⟩

/-- The four-bend conclusion on a mixed row extends through the marked point from
analytic log lengths, without imposing a sign on the relabeled gap ratio. -/
theorem net_mixed_row_four {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (an : ∀ i,AnalyticAt ℝ (L i) F.base.coords) (q : netZeroRate L F.base.coords 2 0)
    (p : ¬netZeroRate L F.base.coords 2 1) :
    ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0 := by
  have qz : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0:=q.mono fun _ e=>neg_eq_zero.mpr e
  have branch : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0≠0 →
      netBends L x 2=0 ∧ netBends L x 4=0 ∧ netBends L x 3=0 ∧ netBends L x 5=0 := by
    filter_upwards [physical_principal_net_rebase net,qz.eventually_nhds] with x reb h
    obtain ⟨_,_,_,_,g⟩:=reb
    intro live;exact (physical_net_one_sided_four_zero pos inj g live h).self_of_nhds
  have b:=net_bends_analytic_of_lengths an
  have choose (k : Fin 6) (h : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 0≠0 → netBends L x k=0) :
      ∀ᶠ x in 𝓝 F.base.coords,netBends L x k=0 := by
    apply (pole_analytic_zero_factor (b 0) (b k) _).resolve_left p
    filter_upwards [h] with x hx
    by_cases z : netBends L x 0=0
    · exact mul_eq_zero_of_left z _
    · exact mul_eq_zero_of_right _ (hx z)
  exact qz.and ((choose 4 (branch.mono fun _ h l=>(h l).2.1)).and
    ((choose 3 (branch.mono fun _ h l=>(h l).2.2.1)).and (choose 5 (branch.mono fun _ h l=>(h l).2.2.2))))

/-- If the differentiation row 2 vanishes, analyticity and the physical table
supply a vanishing directed rate in each other row. -/
theorem net_empty_row_zeros {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (an : ∀ i,AnalyticAt ℝ (L i) F.base.coords) (q : netZeroRate L F.base.coords 2 0)
    (p : netZeroRate L F.base.coords 2 1) :
    (netZeroRate L F.base.coords 0 2 ∨ netZeroRate L F.base.coords 0 1) ∧
    (netZeroRate L F.base.coords 1 2 ∨ netZeroRate L F.base.coords 1 0) := by
  have b:=net_bends_analytic_of_lengths an
  have prod:=physical_net_zero_pair_products pos inj net p (q.mono fun _ e=>neg_eq_zero.mpr e)
  exact ⟨(pole_analytic_zero_factor (b 3) (b 5) (prod.mono fun _ h=>h.1)).imp id (fun h=>h.mono fun _ e=>neg_eq_zero.mp e),
    (pole_analytic_zero_factor (b 1) (b 4) (prod.mono fun _ h=>h.2)).imp (fun h=>h.mono fun _ e=>neg_eq_zero.mp e) id⟩
end
end Ericksen.OneTwist
