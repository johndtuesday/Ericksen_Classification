import Ericksen.MarkedCylinderGerm
import Ericksen.AdaptedTranslation
import Ericksen.OrbitReadings

namespace Ericksen.Plane.Meridian
open Set Filter Topology Local Phase Frame Cartesian Matrix
open scoped ContDiff
noncomputable section

/-- The original universal pressure predicate gives all mixed closedness
relations for the actual source Gram, in the given Cartesian coordinates. -/
theorem closed_source_gram_of_incompressible (c : Chart) (inc : incompressible c) (i j : Fin 3) :
    let force := divergence (placementGram (placed c))
    partialD i (fun y => force y j) c.base.coords = partialD j (fun y => force y i) c.base.coords := by
  obtain ⟨p,_,bp,_⟩ := metric_pressures_of_incompressible c inc
  have gram : placementGram (placed c) =ᶠ[𝓝 c.base.coords] pullMetric (placed c) := by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with y hy
    have df : DifferentiableAt ℝ (placed c) y := (c.smooth.contDiffAt (c.openSource.mem_nhds hy)).differentiableAt (by simp)
    simp only [placementGram,pullMetric,chartJac_eq df]
  have eq := divergence_germ_congr gram
  have read (k l : Fin 3) : partialD k (fun y => divergence (placementGram (placed c)) y l) c.base.coords =
      partialD k (fun y => divergence (pullMetric (placed c)) y l) c.base.coords :=
    congrArg (fun L : V →L[ℝ] ℝ => L (basisVector k)) (eq.fun_comp (fun v : V => v l)).fderiv_eq
  exact (read i j).trans ((Tilt.source_metric_closed_of_pressure c c.hasBase bp i j).trans (read j i).symm)

/-- In a regular polar germ the material unit-direction Gram and the
spatial left stretch have the same trace at corresponding physical points. -/
theorem polar_trace_of_spatial_germ {c : Chart} {q : V} {F : V → V} {τ : ℝ}
    (hr : 0 < q 0) (mark : F3.source q = c.base.coords)
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] F)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).trace=τ) :
    ∀ᶠ t in 𝓝 q, (cylindricalGram F t).trace = τ := by
  have base := c.openSource.mem_nhds c.hasBase
  have fcont : ContinuousAt (placed c) c.base.coords := c.smooth.continuousOn.continuousAt base
  have src := (F3.source_smooth q).continuousAt
  have srcMem : ∀ᶠ t in 𝓝 q,F3.source t ∈ c.source := src.eventually (by rwa [mark])
  have vals : ∀ᶠ t in 𝓝 q,(spatialB c (placed c (F3.source t))).trace = τ :=
    src.eventually (by rw [mark]; exact fcont.eventually fixed)
  filter_upwards [srcMem,vals,agree.eventuallyEq_nhds,
    (continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds hr)] with t hs v ht hp
  have df : DifferentiableAt ℝ (placed c) (F3.source t) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hs)).differentiableAt (by simp)
  have gr := cartesian_gram_of_polar_germ hp df ht
  have eq : jac (placed c) (F3.source t) = gradient c.place (F3.source t) := rfl
  have inv := c.leftInv (F3.source t) hs
  have sp : (spatialB c (placed c (F3.source t))).trace =
      ((jac (placed c) (F3.source t)).transpose*jac (placed c) (F3.source t)).trace := by
    unfold spatialB
    change (let J := gradient c.place (c.inverse (c.place ⟨F3.source t⟩)).coords; J*J.transpose).trace = _
    rw [inv,eq]
    exact trace_mul_comm _ _
  have ort := OrbitPair.trace_orthogonal (F3.rotation (t 1)) (cylindricalGram F t) (F3.rotation_transpose_mul _)
  change (F3.rotation (t 1)*cylindricalGram F t*(F3.rotation (t 1)).transpose).trace = _ at ort
  rw [show rotatedCylinderTensor (cylindricalGram F t) (F3.source t) =
      F3.rotation (t 1)*cylindricalGram F t*(F3.rotation (t 1)).transpose by
    simp only [rotatedCylinderTensor,F3.source,cylinder_axes_at_polar hp]] at gr
  exact ort.symm.trans ((congrArg Matrix.trace gr).symm.trans (sp.symm.trans v))

/-- Listed F5 agreement for a C¹ height germ follows from actual
incompressible equilibrium and the local spatial first invariant. -/
theorem listed_of_incompressible_profile {c : Chart} {q : V} {a κ σ b δ τ : ℝ} {h : ℝ → ℝ}
    (inc : incompressible c) (ha : 0 < a) (vol : a^2*κ*b=1) (hr : 0 < q 0)
    (mark : F3.source q=c.base.coords) (reg : ContDiffAt ℝ 1 h (q 0))
    (agree : placed c ∘ F3.source =ᶠ[𝓝 q] cylinderProfile a κ σ b δ h)
    (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).trace=τ) :
    listedFamily c (.logCylinder a κ σ b 1 ha one_pos vol) :=
  arbitrary_marked_cylinder ha vol hr mark reg (polar_trace_of_spatial_germ hr mark agree fixed) agree
    (radial_axial_zero_of_closed (closed_source_gram_of_incompressible c inc))

end
end Ericksen.Plane.Meridian
