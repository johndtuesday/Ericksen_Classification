import Ericksen.PoleCodazziPrimitive
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Each row of the actual lowered shape is the spatial gradient of an
analytic scalar in developed coordinates. The signed metric pairing is
taken against a true inverse column. -/
theorem pole_shape_gradient {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) (k : Fin 2) :
    let B:=poleShapeEntry L (fun k=>d k-d n) n i j K
    ∃ W : V → ℝ,AnalyticAt ℝ W (K p) ∧ ∀ᶠ z in 𝓝 (K p),∀ m : Fin 2,B k m z=pd m.succ W z := by
  intro B
  let t:=fun k=>d k-d n
  let q:=poleCoordinate K k.succ
  let s:=(![e,f] : Fin 2 → ℝ) k
  obtain ⟨P,aP,gi,gj⟩:=pole_shape_primitive ij ni nj inj phys chart k
  have inv:=centered_pole_inverse_tangents chart
  have src:=chart.2.1
  have back:=chart.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [K.left_inv src] using back.continuousAt.tendsto
  have aw : AnalyticAt ℝ (P ∘ K.symm) (K p) :=
    (show AnalyticAt ℝ P (K.symm (K p)) by rw [K.left_inv src];exact aP).comp back
  refine ⟨fun z=>s*(P ∘ K.symm) z,analyticAt_const.mul aw,?_⟩
  filter_upwards [inv,back.eventually_analyticAt,lim.eventually ((centered_pole_pairing chart).and
    (aP.eventually_analyticAt.and (chart.2.2.1.eventually_analyticAt.and (gi.and gj))))] with z inv az data
  let y:=K.symm z
  let H:=fun (m : Fin 2)=>nullInverseColumn K m.succ z
  have column (m : Fin 2) := inv.2 (basisVector m.succ) (by simp [basisVector,Ne.symm (Fin.succ_ne_zero m)])
  have pairing (a : Fin 3) (ha : a∈[i,j]) :
      poleLeafWeight L t a y*H k a=s*pd a q y := by
    have an : basisVector a n=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> simp [basisVector,ni,nj]
    have eq:=data.1 (basisVector a) (H k) an (column k).1
    dsimp only at eq
    rw [(show fderiv ℝ (K : V → V) y (H k)=basisVector k.succ from (column k).2),
      pole_coordinate_column data.2.2.1,pole_coordinate_column data.2.2.1] at eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> fin_cases k <;> simpa [basisVector,ij,ij.symm,s,q,y,t] using eq
  intro m
  have chain : pd m.succ (P ∘ K.symm) z=fderiv ℝ P y (H m) := by
    unfold pd;rw [fderiv_comp z data.2.1.differentiableAt az.differentiableAt];rfl
  have dw:=pole_tangent_read n i j ij ni nj P y (H m) (column m).1
  rw [data.2.2.2.1,data.2.2.2.2] at dw
  have read : pd m.succ (fun z=>s*(P ∘ K.symm) z) z=s*pd m.succ (P ∘ K.symm) z := by
    rw [(null_partial_rules (f:=fun _=>s) (differentiableAt_const _) (data.2.1.differentiableAt.comp z az.differentiableAt) m.succ).2.2]
    simp [pd]
  rw [read,chain,dw]
  change netShapeRate L n i y*poleLeafWeight L t i y*H k i*H m i+
    netShapeRate L n j y*poleLeafWeight L t j y*H k j*H m j=_
  have pi:=pairing i (by simp)
  have pj:=pairing j (by simp)
  dsimp only [q,y] at *
  linear_combination netShapeRate L n i (K.symm z)*H m i*pi+netShapeRate L n j (K.symm z)*H m j*pj

/-- The two Cartesian Codazzi identities hold throughout the same moving
chart, derived from the physical principal Codazzi measurements. -/
theorem pole_cartesian_codazzi {d p : V} {L : Fin 3 → V → ℝ} {X : V → V} {n i j : Fin 3}
    {e f g : ℝ} {h T : ℝ → ℝ} {K : PartialHomeomorph V V} (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (inj : Function.Injective d) (phys : properPhysicalPoleRows d L X n i j p)
    (chart : centeredPoleChart L (fun k=>d k-d n) X n i j p e f g h T K) :
    let B:=poleShapeEntry L (fun k=>d k-d n) n i j K
    ∀ᶠ z in 𝓝 (K p),pd 2 (B 0 0) z=pd 1 (B 0 1) z ∧ pd 2 (B 0 1) z=pd 1 (B 1 1) z := by
  intro B
  have row (k : Fin 2) : ∀ᶠ z in 𝓝 (K p),pd 2 (B k 0) z=pd 1 (B k 1) z := by
    obtain ⟨W,a,h⟩:=pole_shape_gradient ij ni nj inj phys chart k
    filter_upwards [eventually_eventually_nhds.mpr h,a.eventually_analyticAt] with z eq an
    exact (pd_congr (eq.mono fun _ r=>r 0) 2).trans ((pd_commute an.contDiffAt 2 1).trans (pd_congr (eq.mono fun _ r=>r 1) 1).symm)
  have sym : B 1 0=B 0 1 := by
    funext y;dsimp [B,poleShapeEntry,properShapePair];ring
  simpa only [sym] using (row 0).and (row 1)
end
end Ericksen.OneTwist
