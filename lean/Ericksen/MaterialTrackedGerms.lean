import Ericksen.MaterialSweepChain
import Ericksen.ExteriorCollarPath

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- A full ambient material germ has a physical chart representative with the
prescribed simple spectrum, generators and force data. -/
def materialRealizedGerm (d : V) (c : MaterialCircleBand) (g : AmbientGerm (id : V → V)) : Prop :=
  ∃ F : V → V,materialRealizedAt d c F g.base ∧ g.value=↑F

/-- Any realized forward germ in the fixed spectrum is analytic at its mark. -/
theorem material_realized_analytic {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c F x} (h : materialRealizedAt d c F x) : AnalyticAt ℝ F x := by
  obtain ⟨f,b,ag,_,_⟩ := h
  obtain ⟨r,pr,balls⟩ := material_uniform_placement_ball pos inj (norm_nonneg (brackets f.state))
  obtain ⟨P⟩ := balls f le_rfl
  exact ((b ▸ P.analytic _ (mem_ball_self pr)).congr ((b ▸ P.agrees).trans ag))

/-- Read an analytic placement as its physical germ in the full material space. -/
theorem material_realized_sheet {d c F x} (an : AnalyticAt ℝ F x) (h : materialRealizedAt d c F x) :
    materialRealizedGerm d c (sheet (mark:=(id : V → V)) F x) := by
  refine ⟨F,by simpa only [sheet_base] using h,?_⟩
  exact ((sheet_graph F (mark:=id) an F univ).mpr ⟨mem_univ _,EventuallyEq.rfl⟩).2

/-- Tracking any continuous choice of a material point on the moving loop
gives a continuous path of full analytic germs through the finite chain.
Every point of the lift retains a physical representative, including joins. -/
theorem material_chain_lift {d c} {S : MaterialLoopSweep c} {τ : ℕ → I} {start : V → V}
    {n F} (chain : MaterialSweepChain d S τ start n F) (mono : Monotone τ)
    (p : C(I,V)) (onLoop : ∀ t,p t∈range (S.loop t).point)
    (an0 : AnalyticAt ℝ start (p (τ 0))) (real0 : materialRealizedAt d c start (p (τ 0))) :
    ∃ L : I → AmbientGerm (id : V → V),ContinuousOn L (Icc (τ 0) (τ n)) ∧
      L (τ 0)=sheet start (p (τ 0)) ∧ L (τ n)=sheet F (p (τ n)) ∧
      ∀ t∈Icc (τ 0) (τ n),(L t).base=p t ∧ materialRealizedGerm d c (L t) := by
  classical
  induction chain with
  | initial =>
    refine ⟨fun _=>sheet start (p (τ 0)),continuousOn_const,rfl,rfl,?_⟩
    intro t ht; rw [le_antisymm ht.2 ht.1]
    exact ⟨sheet_base ..,material_realized_sheet an0 real0⟩
  | @step i H K U _ _ an ag real piece ih =>
    obtain ⟨L,ct,beginL,endL,truth⟩ := ih
    let a:=τ i; let b:=τ (i+1)
    have ab : a≤b := mono (Nat.le_succ _)
    have before : τ 0≤a := mono (Nat.zero_le _)
    have mem (t) (ht : t∈Icc a b) : p t∈U := piece _ ht (onLoop t)
    have join : sheet (mark:=id) K (p a)=L a := by
      rw [endL]; exact sheets_agree (an _ (mem a ⟨le_rfl,ab⟩)) (ag _ (onLoop a))
    let T (t : I) := if t≤a then L t else sheet (mark:=id) K (p t)
    have left (t) (ht : t∈Icc (τ 0) a) : T t=L t := if_pos ht.2
    have right (t) (ht : t∈Icc a b) : T t=sheet K (p t) := by
      rcases eq_or_lt_of_le ht.1 with h|h
      · subst t; exact (if_pos le_rfl).trans join.symm
      · exact if_neg (not_le.mpr h)
    have cR : ContinuousOn (fun t=>sheet (mark:=id) K (p t)) (Icc a b) :=
      (sheet_continuousOn continuous_id K).comp p.continuous.continuousOn (fun t ht=>an _ (mem t ht))
    have cover : Icc (τ 0) b⊆Icc (τ 0) a ∪ Icc a b := by
      intro t ht; rcases le_total t a with h|h
      · exact Or.inl ⟨ht.1,h⟩
      · exact Or.inr ⟨h,ht.2⟩
    refine ⟨T,(ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc (ct.congr left) (cR.congr right)).mono cover,
      (left _ ⟨le_rfl,before⟩).trans beginL,right b ⟨ab,le_rfl⟩,?_⟩
    intro t ht; rcases cover ht with h|h
    · rw [left t h]; exact truth t h
    · rw [right t h]; exact ⟨sheet_base ..,material_realized_sheet (an _ (mem t h)) (real _ (mem t h)).2⟩

/-- A path marked on any attained material sweep has a continuous physical
lift. The final field realizes the entire last loop and the lift starts and
ends on the full ambient germs of the indicated fields. -/
theorem material_tracked_sweep {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c} (S : MaterialLoopSweep c) (start : V → V)
    (seed : ∀ x∈range (S.loop 0).point,materialRealizedAt d c start x)
    (p : C(I,V)) (onLoop : ∀ t,p t∈range (S.loop t).point) :
    ∃ (L : C(I,AmbientGerm (id : V → V))) (F : V → V),
      L 0=sheet start (p 0) ∧ L 1=sheet F (p 1) ∧
      (∀ t,(L t).base=p t ∧ materialRealizedGerm d c (L t)) ∧
      ∀ x∈range (S.loop 1).point,materialRealizedAt d c F x := by
  obtain ⟨τ,N,F,z,mono,o,chain,finish⟩ := material_finite_sweep pos inj S start seed
  have h:=seed _ (onLoop 0)
  obtain ⟨L,ct,at0,at1,phys⟩ := material_chain_lift chain mono p onLoop
    (z.symm ▸ material_realized_analytic pos inj h) (z.symm ▸ h)
  simp only [z,o] at ct at0 at1 phys
  have full : Icc (0:I) 1=univ := Set.Icc_bot_top
  exact ⟨⟨L,continuous_iff_continuousOn_univ.mpr (full ▸ ct)⟩,F,at0,at1,fun t=>phys t ⟨bot_le,le_top⟩,finish⟩

end
end Ericksen.Plane.Dilation
