import Ericksen.MovingFrameDual

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- Values on a regular frame determine a linear reading, with any real normed codomain. -/
theorem frame_reading_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Fin 3 → V → V} {y : V} (live : (movingFrameMatrix E y).det≠0)
    {A B : V →L[ℝ] F} (agree : ∀ i,A (E i y)=B (E i y)) : A=B := by
  ext1 v
  rw [←frame_dual_expansion live v]
  simp only [map_sum,map_smul,agree]

/-- An alternating derivative vanishing on all nine ordered frame pairs vanishes on every pair. -/
theorem closed_on_spanning_frame {a : LeafForm} {E : Fin 3 → V → V} {y : V}
    (live : (movingFrameMatrix E y).det≠0)
    (pairs : ∀ i j,leafExterior a y (E i y) (E j y)=0) :
    ∀ u v,leafExterior a y u v=0 := by
  let D:=fderiv ℝ a y
  have sym : D=D.flip := frame_reading_ext live fun i=>frame_reading_ext live fun j=>sub_eq_zero.mp (pairs i j)
  intro u v
  exact sub_eq_zero.mpr (DFunLike.congr_fun (DFunLike.congr_fun sym u) v)

/-- The dual of a commuting C¹ frame is closed on an actual neighborhood.
Nondegeneracy at the single marked point suffices. -/
theorem commuting_frame_dual_closed {E : Fin 3 → V → V} {z : V}
    (sm : ∀ i,ContDiffAt ℝ 1 (E i) z) (live : (movingFrameMatrix E z).det≠0)
    (comm : ∀ᶠ y in 𝓝 z,∀ i j,Ericksen.Compatibility.bracket (E i) (E j) y=0) :
    ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ 1 (frameDual E i) y ∧ ∀ u v,leafExterior (frameDual E i) y u v=0 := by
  have localRank:=frame_nonsingular_near (fun i=>(sm i).continuousAt) live
  filter_upwards [eventually_eventually_nhds.mpr localRank,comm,eventually_all.mpr (fun i=>(sm i).eventually (by decide))]
    with y valid br dy
  intro i
  have sy:=frame_dual_regular dy valid.self_of_nhds i
  refine ⟨sy,closed_on_spanning_frame valid.self_of_nhds (fun j k=>?_)⟩
  exact closed_on_commuting_pair (sy.differentiableAt le_rfl) ((dy j).differentiableAt le_rfl)
    ((dy k).differentiableAt le_rfl) (valid.mono fun _ h=>frame_dual_reading h i j)
    (valid.mono fun _ h=>frame_dual_reading h i k) (sub_eq_zero.mp (br j k))

/-- A primitive whose full derivative agrees locally with a one-form
smooth at the mark is smooth there. Each finite order may use its own
neighborhood. -/
theorem primitive_smooth_at_mark {p : V → ℝ} {a : LeafForm} {z : V}
    (sm : ContDiffAt ℝ ∞ a z) (der : ∀ᶠ y in 𝓝 z,HasFDerivAt p (a y) y) :
    ContDiffAt ℝ ∞ p z := by
  apply contDiffAt_infty.mpr
  intro n
  cases n with
  | zero =>
    obtain ⟨U,hU,op,mem⟩:=mem_nhds_iff.mp der
    exact contDiffAt_zero.mpr ⟨U,op.mem_nhds mem,fun y hy=>(hU hy).continuousAt.continuousWithinAt⟩
  | succ n =>
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    exact ⟨a,Filter.eventually_iff_exists_mem.mp der,contDiffAt_infty.mp sm n⟩

/-- The three duals have simultaneous smooth primitives vanishing at the
mark, with their exact Cartesian derivatives on a common neighborhood. -/
theorem commuting_coframe_potentials {E : Fin 3 → V → V} {z : V}
    (sm : ∀ i,ContDiffAt ℝ ∞ (E i) z) (live : (movingFrameMatrix E z).det≠0)
    (comm : ∀ᶠ y in 𝓝 z,∀ i j,Ericksen.Compatibility.bracket (E i) (E j) y=0) :
    ∃ p : Fin 3 → V → ℝ,(∀ i,p i z=0) ∧ (∀ i,ContDiffAt ℝ ∞ (p i) z) ∧
      ∀ᶠ y in 𝓝 z,∀ i,HasFDerivAt (p i) (frameDual E i y) y := by
  have closed:=commuting_frame_dual_closed (fun i=>contDiffAt_infty.mp (sm i) 1) live comm
  choose T h using fun i=>pressure_of_closed_form (frameDual E i) z (closed.mono fun y hy=>
    ⟨(hy i).1,fun v w=>sub_eq_zero.mp ((hy i).2 v w)⟩)
  refine ⟨fun i y=>T i y-T i z,fun i=>sub_self _,fun i=>(primitive_smooth_at_mark (frame_dual_regular sm live i) (h i)).sub contDiffAt_const,?_⟩
  exact eventually_all.mpr fun i=>(h i).mono fun _ d=>d.sub_const _

end
end Ericksen.Variable
