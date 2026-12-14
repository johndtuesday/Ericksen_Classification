import Ericksen.PolarFrozenSliceJets
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Simultaneous value, gradient, and Hessian bounds on a plane scalar give
an order-one physical horizontal jet when lifted constantly in height. -/
theorem pole_drop_jet_of_readings {F : P → ℝ} {x : V} {r A : ℝ} (pr : 0<r) (pA : 0≤A)
    (reg : ContDiffAt ℝ 2 F (poleDropHeight x)) (val : |F (poleDropHeight x)|≤A*r)
    (one : ∀ a, |dir (basisVector a) F (poleDropHeight x)|≤A)
    (two : ∀ a b,r*|dir (basisVector a) (dir (basisVector b) F) (poleDropHeight x)|≤A) :
    PoleScalarJet r x (F ∘ poleDropHeight) (A*r) := by
  have smooth := reg.comp x poleDropHeight.contDiff.contDiffAt
  obtain ⟨hor,ax⟩ := pole_drop_partial (reg.differentiableAt (by decide))
  obtain ⟨hh,hz,zh⟩ := pole_drop_second reg
  have st (a : Fin 2) : poleStep r a.castSucc=r := by fin_cases a <;> rfl
  have first (a : Fin 2) : |poleJetD r a.castSucc (F ∘ poleDropHeight) x|≤A*r := by
    rw [poleJetD,st,hor,abs_mul,abs_of_pos pr,mul_comm A]; exact mul_le_mul_of_nonneg_left (one a) pr.le
  have second (a b : Fin 2) : |poleJetD r a.castSucc (poleJetD r b.castSucc (F ∘ poleDropHeight)) x|≤A*r := by
    rw [pole_scaled_second smooth,st,st,hh,abs_mul,abs_of_nonneg (mul_nonneg pr.le pr.le),mul_assoc,mul_comm A]
    exact mul_le_mul_of_nonneg_left (two a b) pr.le
  refine ⟨smooth,val,Fin.forall_fin_succ'.mpr ⟨first,?_⟩,?_⟩
  · rw [show Fin.last 2=(2:Fin 3) from rfl,poleJetD,ax,mul_zero,abs_zero]; positivity
  · intro a b;refine Fin.lastCases (motive:=fun k => |poleJetD r a (poleJetD r k (F ∘ poleDropHeight)) x|≤A*r) ?_ ?_ b
    · dsimp only; rw [pole_scaled_second smooth,show Fin.last 2=(2:Fin 3) from rfl,hz,mul_zero,abs_zero];positivity
    · intro b; refine Fin.lastCases (motive:=fun k => |poleJetD r k (poleJetD r b.castSucc (F ∘ poleDropHeight)) x|≤A*r) ?_ (fun k=>second k b) a
      dsimp only;rw [pole_scaled_second smooth,show Fin.last 2=(2:Fin 3) from rfl,zh,mul_zero,abs_zero];positivity

/-- At either genuine pole the measured Cartesian phase, frozen in height,
has a uniform order-one two-jet on every smaller cap of a fixed positive width. -/
theorem pole_frozen_phase_orders {d c q U spinRate S e} (g : DevelopedPolarFamily d c q U spinRate S)
    (pole : e=0 ∨ e=Real.pi) (jet : PoleAnnularControl g e) :
    ∃ η>0,∀ t : ℝ,t≤η → ∀ v : Fin 2,
      PoleJetOrder (fun z : {z : poleSide e // poleSideRadius z≤t} => poleSideRadius z.val)
        (fun z => (poleJetFrame g t z).chart.base.coords) 1
        (fun z => poleShellHorizontalComponent g z.val.val v ∘ poleDropHeight) := by
  obtain ⟨u,pu,A,pA,zero⟩ := pole_physical_phase_order_cap g pole jet 0
  obtain ⟨v,pv,B,pB,one⟩ := pole_physical_phase_order_cap g pole jet 1
  obtain ⟨s,ps,C,pC,two⟩ := pole_physical_phase_hessians g pole jet
  refine ⟨min u (min v s),lt_min pu (lt_min pv ps),?_⟩
  intro t ht a
  let K := A+B+C
  have pK : 0≤K := by dsimp [K];linarith
  refine ⟨K,pK,?_⟩;intro z
  let x := (poleJetFrame g t z).chart.base.coords
  let r := poleSideRadius z.val
  have xy : poleDropHeight x=poleShellPlanarPoint z.val.val := by
    rw [show x=tubeLogPosition (poleUnitLabel z.val.val) from g.mark _];rfl
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.val.property.1.1 z.val.val.property.1.2
  have limit := z.property.trans ht
  have h0 := zero z.val (limit.trans (min_le_left ..)) (Fin.elim0) a
  have h1 (b : Fin 2) := one z.val (limit.trans ((min_le_right ..).trans (min_le_left ..))) ![b] a
  have h2 := two z.val (limit.trans ((min_le_right ..).trans (min_le_right ..))) a
  simp only [pow_one]
  apply pole_drop_jet_of_readings (x:=x) pr pK
  · rw [xy];exact (h2 0 0).1
  · rw [xy];have h : r⁻¹ * |poleShellHorizontalComponent g z.val.val a (poleShellPlanarPoint z.val.val)|≤A := by
      simpa [PolePhaseWordBound,polePlaneWord] using h0.2
    rw [←div_eq_inv_mul] at h
    exact ((div_le_iff₀ pr).mp h).trans (mul_le_mul_of_nonneg_right (by dsimp [K];linarith) pr.le)
  · intro b;rw [xy]
    have h := (h1 b).2
    simpa [r,PolePhaseWordBound,List.ofFn_succ,polePlaneWord,pr.ne',show poleSideRadius z.val≠0 from pr.ne'] using
      h.trans (show B≤K by dsimp [K];linarith)
  · intro b j;rw [xy];exact (h2 b j).2.trans (by dsimp [K];linarith)
end
end Ericksen.Plane.Dilation
