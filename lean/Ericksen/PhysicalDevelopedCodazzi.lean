import Ericksen.NullShapePrimitives
import Ericksen.NullInverseFrame
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- The pulled-back covariant shape is symmetric for every pair of
developed slots. -/
theorem developed_null_shape_symm (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (i j : Fin 3) : developedNullShape L t K i j=developedNullShape L t K j i := by
  funext y;unfold developedNullShape;ring

/-- The shape components with a lowered lapse or height index are the
derivatives of the corresponding integrated material one-form transported
by the inverse chart. The metric interchanges lapse and height on lowering. -/
theorem developed_null_shape_row {L : Fin 3 → V → ℝ} {t p : V} {Z P : V → ℝ} {K : PartialHomeomorph V V}
    (h : isMovingMiddlePoleChart L t p Z K) (ap : AnalyticAt ℝ P p) {q : V → ℝ} {j : Fin 3}
    (slot : (q=Z ∧ j=1) ∨ (q=netLapse L 1 ∧ j=2))
    (d₀ : pd 0 P =ᶠ[𝓝 p] fun y=>netShapeRate L 1 0 y*pd 0 q y)
    (d₂ : pd 2 P =ᶠ[𝓝 p] fun y=>netShapeRate L 1 2 y*pd 2 q y) :
    AnalyticAt ℝ (P ∘ K.symm) (K p) ∧ ∀ᶠ y in 𝓝 (K p),∀ i : Fin 3,i≠0 →
      pd i (P ∘ K.symm) y=developedNullShape L t K i j y := by
  have base := K.left_inv h.2.1
  have back:=h.2.2.2.1
  have lim : Tendsto K.symm (𝓝 (K p)) (𝓝 p) := by simpa only [base] using back.continuousAt.tendsto
  refine ⟨(show AnalyticAt ℝ P (K.symm (K p)) by rw [base];exact ap).comp back,?_⟩
  filter_upwards [lim.eventually (ap.eventually_analyticAt.and (d₀.and d₂)),back.eventually_analyticAt,
    null_inverse_pairings h,null_inverse_frame h] with y a b pair inv
  intro i hi
  let H := fun m=>nullInverseColumn K m y
  let o:=K.symm y
  have horiz : H i 1=0 := by change nullInverseColumn K i y 1=0; rw [(inv i).2];simp [basisVector,hi,Ne.symm hi]
  have lower (k : Fin 3) (hk : k≠1) : pd k q o=poleLeafWeight L t k o*H j k := by
    rcases slot with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (pair.1 k hk).1.symm
    · exact (pair.1 k hk).2.symm
  change (fderiv ℝ (P ∘ K.symm) y) (basisVector i)=_
  rw [fderiv_comp (f:=(K.symm : V → V)) y a.1.differentiableAt b.differentiableAt,ContinuousLinearMap.comp_apply]
  change fderiv ℝ P o (H i)=_
  rw [null_leaf_reading_apply P o (H i) horiz,nullLeafReading,a.2.1,a.2.2,lower 0 (by decide),lower 2 (by decide)]
  dsimp only [developedNullShape,poleLeafWeight,H,nullInverseColumn,o];ring

/-- The covariant Codazzi equations of the physical middle pole give both
ordinary closed rows in any specified moving null chart. This discharges
the archived Stage 9 proposition without a choice of transverse velocity. -/
theorem physical_developed_codazzi_rows {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {Z : V → ℝ} {K : PartialHomeomorph V V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (chart : isMovingMiddlePoleChart L (fun i=>d i-d 1) F.base.coords Z K) :
    developedShapeClosed L (fun i=>d i-d 1) K F.base.coords := by
  have ord := net_ratio_positive_of_order (w:=fun i=>(d i)⁻¹) (fun i=>inv_pos.mpr (pos i))
    ((inv_lt_inv₀ (pos 0) (pos 1)).mpr hi) ((inv_lt_inv₀ (pos 1) (pos 2)).mpr lo)
  have reg := (physical_net_chart_analytic pos inj net ord).self_of_nhds.1
  let t:=fun i=>d i-d 1
  let B:=developedNullShape L t K
  have row (j : Fin 3) (q : V → ℝ) (which : q∈[netLapse L 1,Z])
      (slot : (q=Z ∧ j=1) ∨ (q=netLapse L 1 ∧ j=2)) :
      pd 2 (B 1 j) =ᶠ[𝓝 (K F.base.coords)] pd 1 (B 2 j) := by
    obtain ⟨P,a,g,k⟩:=physical_null_shape_primitive pos inj net reg chart which
    obtain ⟨ap,dp⟩:=developed_null_shape_row chart a slot g k
    have dx := null_partial_congr (dp.mono fun _ h=>h 1 (by decide)) 2
    have dz := null_partial_congr (dp.mono fun _ h=>h 2 (by decide)) 1
    filter_upwards [dx,dz,ap.eventually_analyticAt] with y x z an
    exact x.symm.trans ((pd_commute an.contDiffAt 2 1).trans z)
  have first:=row 1 Z (by simp) (Or.inl ⟨rfl,rfl⟩)
  change pd 2 (B 1 1) =ᶠ[_] pd 1 (B 1 2) ∧ pd 2 (B 1 2) =ᶠ[_] pd 1 (B 2 2)
  have symm : B 2 1=B 1 2 := developed_null_shape_symm _ _ _ _ _
  rw [symm] at first
  exact ⟨first,row 2 _ (by simp) (Or.inr ⟨rfl,rfl⟩)⟩

/-- The physical fully coupled net at positive signed speeds yields one
jointly analytic Hessian potential, both material velocities, and (N2)
with analytic profiles, for each normalized common-similarity rate. -/
theorem physical_null_transport_normal_form {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (rate : γ=0 ∨ γ=1) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords)
    (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) :
    let t:=fun i=>d i-d 1
    ∃ (Z : V → ℝ) (K : PartialHomeomorph V V),isMovingMiddlePoleChart L t F.base.coords Z K ∧
      physicalNullTransport L t F.base.coords Z K := by
  intro t
  obtain ⟨Z,K,h,imp⟩:=physical_null_transport_reduction rate pos inj lo hi net law initial coupled
  exact ⟨Z,K,h,imp (physical_developed_codazzi_rows pos inj lo hi net h)⟩

end
end Ericksen.OneTwist
