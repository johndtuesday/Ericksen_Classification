import Ericksen.AxialSlopeModel

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Phase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common two-sided rectangle for any local property of the meridian coordinates. -/
theorem meridian_rectangle {y : P} {H : P → Prop} (h : ∀ᶠ q in 𝓝 y,H q) :
    ∃ ε : ℝ,0<ε ∧ ∀ r∈Ioo (y 0-ε) (y 0+ε),∀ j∈Ioo (y 1-ε) (y 1+ε),H ![r,j] := by
  obtain ⟨ε,hε,inc⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,fun r hr j hj => inc ?_⟩
  rw [ball_pi y hε]
  intro i _
  change ![r,j] i ∈ Metric.ball (y i) ε
  rw [Real.ball_eq_Ioo]
  fin_cases i
  · exact hr
  · exact hj

/-- Uniqueness for a scalar multiple of a locally controlled state field on
an entire interval, from agreement at any interior time. -/
theorem weighted_interval_unique {a b s : ℝ} {F : E → E} {U : Set E} {K B : NNReal}
    (lip : LipschitzOnWith K F U) {c : ℝ → ℝ} (bd : ∀ t∈Ioo a b,‖c t‖₊≤B)
    {f g : ℝ → E} (hs : s∈Ioo a b) (base : f s=g s)
    (df : ∀ t∈Ioo a b,HasDerivAt f (c t • F (f t)) t ∧ f t∈U)
    (dg : ∀ t∈Ioo a b,HasDerivAt g (c t • F (g t)) t ∧ g t∈U) :
    EqOn f g (Ioo a b) := by
  exact ODE_solution_unique_of_mem_Ioo (K:=B*K) (v:=fun t x => c t • F x) (s:=fun _ => U)
    (fun t ht => ((lipschitzWith_smul (c t)).weaken (bd t ht)).comp_lipschitzOnWith lip) hs df dg base

/-- The two ordinary coordinate derivatives of a normalized meridian patch. -/
theorem meridian_slice_derivatives (X : P → E) (F : Fin 2 → E → E) {r j : ℝ} (hr : r≠0)
    (dx : DifferentiableAt ℝ X ![r,j])
    (push : ∀ i,fderiv ℝ X ![r,j] (meridianInputField i ![r,j])=F i (X ![r,j])) :
    HasDerivAt (fun t => X ![t,j]) (r⁻¹ • F 0 (X ![r,j])) r ∧
    HasDerivAt (fun t => X ![r,t]) (r⁻¹ • F 1 (X ![r,j])) j := by
  let e := (Pi.basisFun ℝ (Fin 2))
  have dr : HasDerivAt (fun t : ℝ => (![t,j] : P)) (e 0) r := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · simpa [e,Pi.basisFun_apply] using hasDerivAt_id r
    · simpa [e,Pi.basisFun_apply] using hasDerivAt_const r j
  have dz : HasDerivAt (fun t : ℝ => (![r,t] : P)) (e 1) j := by
    apply hasDerivAt_pi.mpr; intro i; fin_cases i
    · simpa [e,Pi.basisFun_apply] using hasDerivAt_const j r
    · simpa [e,Pi.basisFun_apply] using hasDerivAt_id j
  have read (i) : r⁻¹ • F i (X ![r,j])=fderiv ℝ X ![r,j] (e i) := by
    rw [←push]
    change r⁻¹ • fderiv ℝ X ![r,j] (r • e i)=_
    simp [map_smul,smul_smul,hr]
  rw [read 0,read 1]
  exact ⟨dx.hasFDerivAt.comp_hasDerivAt r dr,dx.hasFDerivAt.comp_hasDerivAt j dz⟩

/-- Axial stationarity at one mark gives axial independence throughout one
open rectangle. The axial initial-value problem is solved at the marked radius,
then radial uniqueness is applied on the same radius interval for every label. -/
theorem axial_fixed_rectangle (X : P → E) (F : Fin 2 → E → E) {y : P} (hy : 0<y 0)
    (reg : ∀ i,ContDiffAt ℝ 1 (F i) (X y)) (fixed : F 1 (X y)=0)
    (patch : ∀ᶠ q in 𝓝 y,DifferentiableAt ℝ X q ∧
      ∀ i,fderiv ℝ X q (meridianInputField i q)=F i (X q)) :
    ∃ ε : ℝ,0<ε ∧ ∀ r∈Ioo (y 0-ε) (y 0+ε),∀ j∈Ioo (y 1-ε) (y 1+ε),
      X ![r,j]=X ![r,y 1] := by
  obtain ⟨L,U,hu,lip⟩ := (reg 0).exists_lipschitzOnWith
  obtain ⟨K,V,hv,liz⟩ := (reg 1).exists_lipschitzOnWith
  have ct := patch.self_of_nhds.1.continuousAt
  let B := ‖(y 0)⁻¹‖₊+1
  have bd : ∀ᶠ q : P in 𝓝 y,‖(q 0)⁻¹‖₊<B :=
    ((continuous_apply (0:Fin 2)).continuousAt.inv₀ hy.ne').nnnorm.eventually_lt continuousAt_const (by simp [B])
  have pos : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  obtain ⟨ε,hε,rect⟩ := meridian_rectangle ((((patch.and (ct hu)).and (ct hv)).and bd).and pos)
  have center (i : Fin 2) : y i ∈ Ioo (y i-ε) (y i+ε) := ⟨by linarith,by linarith⟩
  have atMark : (![y 0,y 1] : P)=y := by ext i; fin_cases i <;> rfl
  have start : EqOn (fun j => X ![y 0,j]) (fun _ => X y) (Ioo (y 1-ε) (y 1+ε)) := by
    apply weighted_interval_unique liz (c:=fun _ => (y 0)⁻¹) (B:=‖(y 0)⁻¹‖₊)
      (fun _ _ => le_rfl) (center 1) (congrArg X atMark)
    · intro j hj
      have h := rect _ (center 0) j hj
      exact ⟨(meridian_slice_derivatives X F hy.ne' h.1.1.1.1.1 h.1.1.1.1.2).2,h.1.1.2⟩
    · intro j _
      exact ⟨by simpa [fixed] using hasDerivAt_const j (X y),mem_of_mem_nhds hv⟩
  refine ⟨ε,hε,?_⟩
  intro r hr j hj
  have solve (k) (hk : k∈Ioo (y 1-ε) (y 1+ε)) (s) (hs : s∈Ioo (y 0-ε) (y 0+ε)) := by
    have h := rect s hs k hk
    exact And.intro (meridian_slice_derivatives X F h.2.ne' h.1.1.1.1.1 h.1.1.1.1.2).1 h.1.1.1.2
  exact weighted_interval_unique lip (B:=B) (c:=Inv.inv)
    (fun s hs => (rect s hs _ (center 1)).1.2.le) (center 0)
    ((start hj).trans (start (center 1)).symm) (solve j hj) (solve _ (center 1)) hr

end
end Ericksen.Plane.CylinderModes
