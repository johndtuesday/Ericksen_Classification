import Ericksen.PrincipalSurfaceCoordinates
import Ericksen.FinitePathResolvent

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Local Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A regular immersed surface locally fills the regular level in which it
lies. Every prescribed neighborhood of the parameter mark covers an
ambient neighborhood in that level. Both regularity conditions are tested
only at the mark. -/
theorem surface_fills_regular_level {X : P→V} {L : V→ℝ} {z : P}
    (sx : ContDiffAt ℝ 1 X z) (sl : ContDiffAt ℝ 1 L (X z))
    (rank : Function.Injective (fderiv ℝ X z)) {v : V} (live : fderiv ℝ L (X z) v≠0)
    (law : (L ∘ X) =ᶠ[𝓝 z] fun _=>L (X z)) {U : Set P} (hu : U∈𝓝 z) :
    ∀ᶠ y in 𝓝 (X z), L y=L (X z) → ∃ u∈U,X u=y := by
  let o : P×ℝ := (z,0)
  let Y (q : P×ℝ) := X q.1+q.2 • v
  let K (q : P×ℝ) := (q.1,L (Y q))
  have base : Y o=X z := by simp [Y,o]
  have sy : ContDiffAt ℝ 1 Y o := (sx.comp o contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have sk : ContDiffAt ℝ 1 K o := contDiffAt_fst.prodMk ((base ▸ sl).comp o sy)
  let D := fderiv ℝ X z
  let N := fderiv ℝ L (X z)
  let S := D.comp (ContinuousLinearMap.fst ℝ P ℝ)+(ContinuousLinearMap.snd ℝ P ℝ).smulRight v
  have dy : HasFDerivAt Y S o :=
    ((sx.differentiableAt le_rfl).hasFDerivAt.comp o (hasFDerivAt_fst)).add
      ((ContinuousLinearMap.snd ℝ P ℝ).smulRight v).hasFDerivAt
  have dl : HasFDerivAt L N (Y o) := by rw [base];exact (sl.differentiableAt le_rfl).hasFDerivAt
  have dk : HasFDerivAt K ((ContinuousLinearMap.fst ℝ P ℝ).prod (N.comp S)) o :=
    hasFDerivAt_fst.prodMk (dl.comp o dy)
  have flat := law.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z (sl.differentiableAt le_rfl) (sx.differentiableAt le_rfl),fderiv_const] at flat
  have normal (w : P) : N (D w)=0 := DFunLike.congr_fun flat w
  have rate (q : P×ℝ) : N (S q)=q.2 * N v := by
    change N (D q.1+q.2 • v)=_
    rw [map_add,map_smul,normal,zero_add];rfl
  have ir : Function.Injective S := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective S.toLinearMap)
    apply LinearMap.ker_eq_bot'.mpr
    intro q h
    change S q=0 at h
    have q0 : q.2=0 := (mul_eq_zero.mp ((rate q).symm.trans (h ▸ map_zero N))).resolve_right live
    have q1 : q.1=0 := rank (by change D q.1=D 0;simpa [S,q0] using h)
    exact Prod.ext q1 q0
  have ik : Function.Injective ((ContinuousLinearMap.fst ℝ P ℝ).prod (N.comp S)) := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective ((ContinuousLinearMap.fst ℝ P ℝ).prod (N.comp S)).toLinearMap)
    apply LinearMap.ker_eq_bot'.mpr
    intro q h
    have h1 : q.1=0 := congrArg Prod.fst h
    have h2 : N (S q)=0 := congrArg Prod.snd h
    exact Prod.ext h1 ((mul_eq_zero.mp ((rate q).symm.trans h2)).resolve_right live)
  have dim : Module.finrank ℝ (P×ℝ)=Module.finrank ℝ V := by simp [P,V,Module.finrank_prod]
  let A := (LinearEquiv.ofBijective S.toLinearMap
    ⟨ir,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp ir⟩).toContinuousLinearEquiv
  let T := (ContinuousLinearMap.fst ℝ P ℝ).prod (N.comp S)
  let B := (LinearEquiv.ofBijective T.toLinearMap
    ⟨ik,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ik⟩).toContinuousLinearEquiv
  have da : HasFDerivAt Y (A : (P×ℝ)→L[ℝ]V) o := dy
  have db : HasFDerivAt K (B : (P×ℝ)→L[ℝ](P×ℝ)) o := dk
  let e:=sy.toPartialHomeomorph Y da le_rfl
  let k:=sk.toPartialHomeomorph K db le_rfl
  have mo : o∈e.source := sy.mem_toPartialHomeomorph_source da le_rfl
  have mk : o∈k.source := sk.mem_toPartialHomeomorph_source db le_rfl
  have mt : X z∈e.target := base ▸ e.map_source mo
  have back : e.symm (X z)=o := base ▸ e.left_inv mo
  have tend : Tendsto e.symm (𝓝 (X z)) (𝓝 o) := back ▸ (e.symm.continuousAt mt).tendsto
  have seed : Tendsto (fun q : P×ℝ=>(q.1,(0:ℝ))) (𝓝 o) (𝓝 o) := continuous_fst.continuousAt.prodMk_nhds continuousAt_const
  have pt : Tendsto (fun q : P×ℝ=>q.1) (𝓝 o) (𝓝 z) := continuous_fst.continuousAt.tendsto
  filter_upwards [e.open_target.mem_nhds mt,tend (k.open_source.mem_nhds mk),tend (seed (k.open_source.mem_nhds mk)),
    tend (pt (inter_mem hu law))] with y hy inner hs data
  let q:=e.symm y
  have hit : Y q=y := e.right_inv hy
  change q.1∈U ∧ L (X q.1)=L (X z) at data
  intro eq
  have atSeed : Y (q.1,0)=X q.1 := by simp [Y]
  have eqK : K q=K (q.1,0) := Prod.ext rfl (by change L (Y q)=L (Y (q.1,0));rw [hit,atSeed,eq];exact data.2.symm)
  have agree : q=(q.1,0) := k.injOn inner hs eqK
  exact ⟨q.1,data.1,atSeed.symm.trans ((congrArg Y agree).symm.trans hit)⟩

end
end Ericksen.Variable
