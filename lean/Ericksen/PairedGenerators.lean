import Ericksen.EuclideanRigidity

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Compatibility Matrix
open scoped ContDiff

private theorem scalar_action (f : V → V) {z : V} (df : DifferentiableAt ℝ f z) (v : V) (i : Fin 3) :
    fderiv ℝ (fun q => f q i) z v = fderiv ℝ f z v i :=
  DFunLike.congr_fun (hasFDerivAt_pi'.mp df.hasFDerivAt i).fderiv v

/-- Change the basis-tested strain-rate equation to Cartesian coordinates in a development
φ. The velocity W in those coordinates must agree locally with the actual push-forward. -/
theorem developed_cartesian_rate (e : Fin 3 → V → V) (φ Y W : V → V) (w : Vec 3)
    (units : ∀ i, w i ≠ 0) (z : V) (γ : ℝ) (dφ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y)
    (dw : DifferentiableAt ℝ W (φ z))
    (agree : W ∘ φ =ᶠ[𝓝 z] fun q => fderiv ℝ φ q (Y q))
    (g : gram (fun i a => velocity e (fun a q => φ q a) i a z) w)
    (law : rulerRate e (fun a q => φ q a) Y γ w z) : rate (fderiv ℝ W (φ z)) γ := by
  let b := fun i => fderiv ℝ φ z (e i z)
  have col (i a) : velocity e (fun a q => φ q a) i a z = b i a :=
    scalar_action _ dφ.self_of_nhds _ _
  have metric : gram b w := by simpa only [col] using g
  apply rate_of_frame _ _ w b metric units
  intro i j
  have term (i a) : along (e i) (along Y (fun q => φ q a)) z = fderiv ℝ W (φ z) (b i) a := by
    have eq : along Y (fun q => φ q a) =ᶠ[𝓝 z] fun q => (W (φ q)) a := by
      filter_upwards [agree,dφ] with q hq dq
      exact (scalar_action φ dq (Y q) a).trans (congrFun hq a).symm
    change fderiv ℝ (along Y (fun q => φ q a)) z (e i z) = _
    rw [eq.fderiv_eq]
    change fderiv ℝ (fun q => (W ∘ φ) q a) z (e i z) = _
    rw [scalar_action (W ∘ φ) (dw.comp z dφ.self_of_nhds),fderiv_comp z dw dφ.self_of_nhds]
    rfl
  have l := law i j
  simp only [term,col,Finset.sum_add_distrib] at l
  simpa only [dot,metric i j] using l

/-- A pair of Cartesian generators with the same rate and the actual differential
intertwining on an open neighborhood. The nonzero base velocity can be prescribed. -/
def pairedMotion (c : Chart) (y v : V) (γ : ℝ) := ∃ current material : Generator γ,
  current.field y = v ∧ (v ≠ 0 → material.field (inverseCoord c y) ≠ 0) ∧ near c.target y (fun z =>
    fderiv ℝ (inverseCoord c) z (current.field z) = material.field (inverseCoord c z))

private lemma inverse_smooth (c : Chart) {z : V} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (inverseCoord c) z :=
  c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)

/-- A common motion in the two constant Gram rulers has paired affine Cartesian
representatives. Both are translated sums of a dilation and a skew map. -/
theorem generators_of_common_motion (c : Chart) (d : Vec 3) (units : ∀ i, d i ≠ 0)
    (e : Fin 3 → V → V) (y v : V) (γ : ℝ)
    (germs : ∀ᶠ z in 𝓝 y, gram (fun i a => velocity e cartesianCoords i a z) d ∧
      gram (fun i a => velocity e (materialCoords c) i a z) (fun _ => 1))
    (motion : commonMotion c d e y v γ) : pairedMotion c y v γ := by
  obtain ⟨A,b,hbase,N,op,bn,target,law⟩ := motion
  let Y := affineField A b
  have dY (q : V) := (affineField_hasFDerivAt A b q).differentiableAt
  have ay : rate A γ := by
    have eq := developed_cartesian_rate e id Y Y d units y γ
      (Filter.Eventually.of_forall fun _ => differentiableAt_id) (dY y)
      (Filter.Eventually.of_forall fun q => by simp)
      germs.self_of_nhds.1 (law y bn).2.1
    exact (affineField_hasFDerivAt A b y).fderiv ▸ eq
  let ψ := inverseCoord c
  let χ := fun X : V => (c.place ⟨X⟩).coords
  let W := fun q => fderiv ℝ ψ q (Y q)
  let F := W ∘ χ
  have ry (q) (hq : q ∈ c.target) : χ (ψ q) = q := congrArg Current.coords (c.rightInv q hq)
  have sy := inverse_smooth c (target bn)
  have sx (X) (hx : X ∈ c.source) : ContDiffAt ℝ ∞ χ X := c.smooth.contDiffAt (c.openSource.mem_nhds hx)
  have sf (X) (hx : X ∈ c.source) : ContDiffAt ℝ ∞ F X := by
    have right := inverse_smooth c (c.mapsTo X hx)
    have sw : ContDiffAt ℝ ∞ W (χ X) := ((right.fderiv_right (m := ∞) (by simp)).clm_apply
      (A.contDiff.contDiffAt.add contDiffAt_const))
    exact sw.comp X (sx X hx)
  have left (X) (hx : X ∈ c.source) : ψ (χ X) = X := congrArg Material.coords (c.leftInv X hx)
  have role (q) (hq : q ∈ c.target) : F (ψ q) = fderiv ℝ ψ q (Y q) := by
    change W (χ (ψ q)) = W q
    rw [ry q hq]
  have currentNear : ∀ᶠ q in 𝓝 y, q ∈ N ∧ gram (fun i a => velocity e (materialCoords c) i a q) (fun _ => 1) :=
    Filter.Eventually.and (op.mem_nhds bn) (germs.mono fun _ h => h.2)
  have src : ψ y ∈ c.source := c.inverseMapsTo y (target bn)
  have back := (sx (ψ y) src).continuousAt
  have tend : Tendsto χ (𝓝 (ψ y)) (𝓝 y) := by simpa only [ry y (target bn)] using back.tendsto
  have pre : ∀ᶠ X in 𝓝 (ψ y), χ X ∈ N ∧ gram (fun i a => velocity e (materialCoords c) i a (χ X)) (fun _ => 1) :=
    tend.eventually currentNear
  have materialNear : ∀ᶠ X in 𝓝 (ψ y), ContDiffAt ℝ 2 F X ∧ rate (fderiv ℝ F X) γ := by
    filter_upwards [c.openSource.mem_nhds src,pre] with X hx hn
    have tq := target hn.1
    have dF : DifferentiableAt ℝ F (ψ (χ X)) := by rw [left X hx]; exact (sf X hx).differentiableAt (by simp)
    have eq := developed_cartesian_rate e ψ Y F (fun _ => 1) (fun _ => one_ne_zero) (χ X) γ
      (Filter.mem_of_superset (c.openTarget.mem_nhds tq) (fun q hq => (inverse_smooth c hq).differentiableAt (by simp)))
      dF
      (Filter.mem_of_superset (c.openTarget.mem_nhds tq) role) hn.2 (law _ hn.1).2.2
    exact ⟨(sf X hx).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),by simpa only [left X hx] using eq⟩
  obtain ⟨M,eqM⟩ := generator_of_killing_germ F (ψ y) γ materialNear
  let C := generatorOfRate A b γ ay
  have cur (q) : C.field q = Y q := generatorOfRate_field _ _ _ _ _
  have inv : Function.Injective (fderiv ℝ ψ y) := by
    have localId : χ ∘ ψ =ᶠ[𝓝 y] id := Filter.mem_of_superset (c.openTarget.mem_nhds (target bn)) ry
    have idDer := localId.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y ((sx (ψ y) src).differentiableAt (by simp)) (sy.differentiableAt (by simp)),fderiv_id] at idDer
    intro u w eq
    exact ((DFunLike.congr_fun idDer u).symm.trans (congrArg (fderiv ℝ χ (ψ y)) eq)).trans (DFunLike.congr_fun idDer w)
  have moving (nz : v ≠ 0) : M.field (ψ y) ≠ 0 := by
    intro zero
    apply nz
    apply inv
    rw [map_zero,← hbase]
    exact (role y (target bn)).symm.trans (eqM.self_of_nhds.trans zero)
  refine ⟨C,M,(cur y).trans hbase,moving,BlockStress.near_of_eventually c.openTarget (target bn) ?_⟩
  filter_upwards [op.mem_nhds bn,sy.continuousAt.preimage_mem_nhds eqM] with q hq hF
  rw [cur,← role q (target hq)]
  exact hF

/-- The dimension-to-motion implication on the given deformation in both Cartesian bodies. -/
theorem actual_paired_generators (c : Chart) (inc : incompressible c) (d : Vec 3)
    (positive : ∀ i, 0 < d i) (distinct : Function.Injective d)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧
      spatialB c y = BlockStress.conjugate U (diagonal d)) :
    ∃ U : V → Mat, near c.target (c.place c.base).coords fun z =>
      (U z).det = 1 ∧ (U z).transpose*U z=1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧
      (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧
      let e := eigenFrame d U
      let s := state17 e (measured e d) z
      (∀ u : Vec 4, motionColumns d s u = 0 → pairedMotion c z (spatialPart e z u) (u 3)) ∧
      (DimensionBound d → s ≠ 0 → ∃ v : V, v ≠ 0 ∧ ∃ γ : ℝ, pairedMotion c z v γ) := by
  obtain ⟨U,N,op,base,sub,all⟩ := actual_prescribed_similarity c inc d positive distinct fixed
  let e := eigenFrame d U
  have grams (z) (hz : z ∈ N) := chart_grams c d positive U (sub hz) (all z hz).2.1 (all z hz).2.2.1
  have cv (i a) : velocity e cartesianCoords i a = fun z => e i z a := by
    funext z
    change fderiv ℝ (ContinuousLinearMap.proj a : V →L[ℝ] ℝ) z (e i z) = _
    rw [(ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  refine ⟨U,N,op,base,sub,?_⟩
  intro z hz
  obtain ⟨o,orth,diag,sm,motion,rank,nonzero⟩ := all z hz
  have geom : ∀ᶠ q in 𝓝 z, gram (fun i a => velocity e cartesianCoords i a q) d ∧
      gram (fun i a => velocity e (materialCoords c) i a q) (fun _ => 1) := by
    filter_upwards [op.mem_nhds hz] with q hq using by simpa only [cv] using grams q hq
  have extend (u) (hu) := generators_of_common_motion c d (fun i => (positive i).ne') e z
    (spatialPart e z u) (u 3) geom (motion u hu)
  refine ⟨o,orth,diag,sm,extend,?_⟩
  intro dim nv
  obtain ⟨u,nz,ker⟩ := rank dim
  exact ⟨_,nonzero u nv nz ker,u 3,extend u ker⟩

end
end Ericksen.Frame
