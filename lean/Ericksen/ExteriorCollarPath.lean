import Ericksen.ExteriorAnalyticGerm
import Ericksen.FiniteCircleContinuation

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Filter Set Topology Metric Local Phase AmbientGerm

/-- Full-germ agreement at a join identifies the two local sections there. -/
theorem sheets_agree {X : Type*} {mark : X → V} {F G : V → V} {x : X}
    (a : AnalyticAt ℝ F (mark x)) (eq : F=ᶠ[𝓝 (mark x)] G) :
    sheet (mark:=mark) F x=sheet G x := by
  classical
  have b:=a.congr eq
  simp only [sheet,dif_pos a,dif_pos b]
  congr 1
  exact eq.germ_eq

/-- Every point of a mesh segment, including its interior, stays within the
prescribed displacement of its initial mark. -/
theorem path_mesh_segments (p : ℝ → V) (ct : ContinuousOn p (Icc 0 1)) {ε : ℝ} (pe : 0<ε) :
    ∃ n : ℕ,0<n ∧ ∀ i : ℕ,i<n → ∀ v∈Icc ((i:ℝ)/n) (((i+1:ℕ):ℝ)/n),
      dist (p v) (p ((i:ℝ)/n))<ε := by
  obtain ⟨δ,pδ,h⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous ct) ε pe
  obtain ⟨n,large⟩:=exists_nat_gt (1/δ)
  have pn : (0:ℝ)<n := (one_div_pos.mpr pδ).trans large
  have short : 1/(n:ℝ)<δ := (div_lt_iff₀ pn).mpr (by have := (div_lt_iff₀ pδ).mp large; nlinarith only [this])
  refine ⟨n,by exact_mod_cast pn,?_⟩
  intro i hi v hv
  have low : 0≤(i:ℝ)/n:=by positivity
  have high : (((i+1:ℕ):ℝ)/n)≤1:=(div_le_iff₀ pn).mpr (by simpa using (show ((i+1:ℕ):ℝ)≤n by exact_mod_cast hi))
  apply h _ ⟨low.trans hv.1,hv.2.trans high⟩ _ ⟨low,hv.1.trans (hv.2.trans high)⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
  have := hv.2
  rw [Nat.cast_succ,add_div] at this
  linarith

/-- A finite chain of analytic collars gives a continuous lift of the marked
path as long as each whole subdivision segment stays in its carrying collar. -/
theorem lift_collar_chain {X : Type*} [TopologicalSpace X] {mark : X → V} (cm : Continuous mark)
    (p : ℝ → X) (ct : Continuous p) (τ : ℕ → ℝ) (order : StrictMono τ)
    {d c e w o start n H} (chain : CollarChain d c e w o start n H)
    (seed : AnalyticAt ℝ start (mark (p (τ 0))))
    (nodes : ∀ i≤n,mark (p (τ i))∈meridianCenters e c.radius (o i))
    (inside : ∀ i<n,∀ v∈Icc (τ i) (τ (i+1)),mark (p v)∈meridianCollar e c.radius w (o i)) :
    ∃ L : ℝ → AmbientGerm mark,ContinuousOn L (Icc (τ 0) (τ n)) ∧
      L (τ 0)=sheet start (p (τ 0)) ∧ (∀ v∈Icc (τ 0) (τ n),(L v).base=p v) ∧
      L (τ n)=sheet H (p (τ n)) ∧ AnalyticAt ℝ H (mark (p (τ n))) := by
  induction chain with
  | initial =>
    refine ⟨fun _=>sheet start (p (τ 0)),continuousOn_const,rfl,?_,rfl,seed⟩
    intro v hv
    rw [le_antisymm hv.2 hv.1,sheet_base]
  | @step i H K _ an agree _ _ _ ih =>
    obtain ⟨L,cL,beginL,track,endL,_⟩:=ih (fun j hj=>nodes j (by omega)) (fun j hj=>inside j (by omega))
    have gap : τ i<τ (i+1):=order (by omega)
    have before : τ 0≤τ i:=order.monotone (Nat.zero_le _)
    have piece (v) (hv : v∈Icc (τ i) (τ (i+1))) := an _ (inside i (by omega) v hv)
    have join : sheet (mark:=mark) K (p (τ i))=L (τ i) := by
      rw [endL]
      exact sheets_agree (piece _ ⟨le_rfl,gap.le⟩) (agree _ (nodes i (by omega)))
    let T (v : ℝ) := if v≤τ i then L v else sheet (mark:=mark) K (p v)
    have left (v) (hv : v∈Icc (τ 0) (τ i)) : T v=L v:=if_pos hv.2
    have right (v) (hv : v∈Icc (τ i) (τ (i+1))) : T v=sheet K (p v) := by
      rcases eq_or_lt_of_le hv.1 with h|h
      · subst v; exact (if_pos le_rfl).trans join.symm
      · exact if_neg (not_le.mpr h)
    have cR : ContinuousOn (fun v=>sheet (mark:=mark) K (p v)) (Icc (τ i) (τ (i+1))) :=
      (sheet_continuousOn cm K).comp ct.continuousOn piece
    have cover : Icc (τ 0) (τ (i+1))⊆Icc (τ 0) (τ i) ∪ Icc (τ i) (τ (i+1)) := by
      intro v hv
      rcases le_total v (τ i) with h|h
      · exact Or.inl ⟨hv.1,h⟩
      · exact Or.inr ⟨h,hv.2⟩
    refine ⟨T,(ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc (cL.congr left) (cR.congr right)).mono cover,
      (left _ ⟨le_rfl,before⟩).trans beginL,?_,right _ ⟨gap.le,le_rfl⟩,piece _ ⟨gap.le,le_rfl⟩⟩
    intro v hv
    rcases cover hv with h|h
    · rw [left v h]; exact track v h
    · rw [right v h,sheet_base]

end
end Ericksen.Plane.ScrewExterior
