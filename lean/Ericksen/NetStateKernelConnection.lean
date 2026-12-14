import Ericksen.RegularNetRankPatches
import Mathlib.Analysis.Calculus.VectorField
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The bracket with any normalized physical direction preserves the
kernel of the state derivative on local differentiable kernel sections. -/
theorem physical_state_kernel_bracket {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let e:=normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S:=physicalNetState d L
    ∀ᶠ y in 𝓝 F.base.coords,∀ (Y : V → V),DifferentiableAt ℝ Y y →
      (∀ᶠ z in 𝓝 y,fderiv ℝ S z (Y z)=0) → ∀ i,fderiv ℝ S y (bracket (e i) Y y)=0 := by
  intro ρ e S
  filter_upwards [(physical_net_evolution_related pos inj net ord).eventually_nhds,net.2.2.2] with y row reg
  intro Y dY ker i
  have sm : ContDiffAt ℝ ∞ S y:=contDiffAt_pi.mpr (net_nine_smooth reg.1 _ _)
  have de : ContDiffAt ℝ ∞ (e i) y:=contDiffAt_const.smul ((reg.1 i).neg.exp.smul contDiffAt_const)
  have rel:=bracket_of_related_fields S (e i) Y (netEvolutionVector i) (fun _=>0) y (sm.of_le (by decide))
    (de.differentiableAt (by decide)) dY ((net_evolution_vector_smooth i).differentiable (by decide) _)
    (differentiableAt_const _) (row.mono fun _ h=>h i) ker
  simpa only [fderiv_const,ContinuousLinearMap.zero_apply,map_zero,sub_zero] using rel.symm

/-- A state-kernel vector annihilates each of the six measured bend
coefficients in the frame brackets. -/
theorem net_kernel_bends {L : Fin 3 → V → ℝ} {y v : V} {A C : ℝ} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y)
    (ker : fderiv ℝ (netNineState (normalizedNetField L A C) (normalizedNetBends L A C)) y v=0) (k : Fin 6) :
    fderiv ℝ (normalizedNetBends L A C k) y v=0 := by
  let S:=netNineState (normalizedNetField L A C) (normalizedNetBends L A C)
  have sm : ContDiffAt ℝ ∞ S y:=contDiffAt_pi.mpr (net_nine_smooth reg A C)
  have eq:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp (sm.differentiableAt (by decide)).hasFDerivAt (Fin.castAdd 3 k)).fderiv) v
  have func : (fun x=>S x (Fin.castAdd 3 k))=normalizedNetBends L A C k:=by funext x;exact Fin.append_left _ _ _
  rw [func] at eq
  exact eq.trans (congrFun ker _)

/-- Jacobi gives the curvature row of the bracket connection. When
the section kills both structure coefficients, their derivatives disappear. -/
theorem net_bracket_connection_flat_row {u v Y : V → V} {a b : V → ℝ} {y : V}
    (su : ContDiffAt ℝ 2 u y) (sv : ContDiffAt ℝ 2 v y) (sy : ContDiffAt ℝ 2 Y y)
    (da : DifferentiableAt ℝ a y) (db : DifferentiableAt ℝ b y)
    (co : bracket u v =ᶠ[𝓝 y] (fun z=>a z • u z+b z • v z))
    (ka : fderiv ℝ a y (Y y)=0) (kb : fderiv ℝ b y (Y y)=0) :
    bracket u (bracket v Y) y-bracket v (bracket u Y) y=
      a y • bracket u Y y+b y • bracket v Y y := by
  have jac : bracket u (bracket v Y) y=bracket (bracket u v) Y y+bracket v (bracket u Y) y :=
    VectorField.leibniz_identity_lieBracket (𝕜:=ℝ) (by norm_num [minSmoothness]) su sv sy
  rw [jac,add_sub_cancel_right]
  change fderiv ℝ Y y (bracket u v y)-fderiv ℝ (bracket u v) y (Y y)=_
  rw [co.self_of_nhds,co.fderiv_eq,((da.hasFDerivAt.smul (su.differentiableAt (by decide)).hasFDerivAt).add
    (db.hasFDerivAt.smul (sv.differentiableAt (by decide)).hasFDerivAt)).fderiv]
  simp [bracket,ka,kb,smul_sub]
  abel

/-- For the physical normalized frame all three independent curvature
rows vanish on state-kernel sections. Each coefficient is the actual
normalized bend in (F.1). -/
theorem physical_state_kernel_flat {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) (A C : ℝ) :
    let e:=normalizedNetField L A C
    let B:=normalizedNetBends L A C
    let S:=netNineState e B
    ∀ᶠ y in 𝓝 F.base.coords,∀ Y : V → V,ContDiffAt ℝ 2 Y y → fderiv ℝ S y (Y y)=0 →
      let flat (i j : Fin 3) (a b : Fin 6):=bracket (e i) (bracket (e j) Y) y-bracket (e j) (bracket (e i) Y) y=
        B a y • bracket (e i) Y y+B b y • bracket (e j) Y y
      flat 0 1 4 5 ∧ flat 1 2 0 1 ∧ flat 2 0 3 2 := by
  intro e B S
  have coeff:=net.2.2.2.mono fun y h=>normalized_net_brackets h.1 A C
  filter_upwards [coeff.eventually_nhds,net.2.2.2] with y co reg
  intro Y sy ker flat
  have se (i) : ContDiffAt ℝ 2 (e i) y:=(show ContDiffAt ℝ ∞ (e i) y from contDiffAt_const.smul ((reg.1 i).neg.exp.smul contDiffAt_const)).of_le (by decide)
  have db (k) : DifferentiableAt ℝ (B k) y:=((net_bends_smooth reg.1 k).div_const _).differentiableAt (by decide)
  have row (i j a b) (eq : bracket (e i) (e j) =ᶠ[𝓝 y] (fun z=>B a z • e i z+B b z • e j z)) : flat i j a b :=
    net_bracket_connection_flat_row (se i) (se j) sy (db a) (db b) eq (net_kernel_bends reg.1 ker a) (net_kernel_bends reg.1 ker b)
  exact ⟨row 0 1 4 5 (co.mono fun _ h=>h.1),row 1 2 0 1 (co.mono fun _ h=>h.2.1),row 2 0 3 2 (co.mono fun _ h=>h.2.2)⟩
end
end Ericksen.OneTwist
