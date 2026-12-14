import Ericksen.FiniteOrbitAtlas

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

/-- Ambient parametrization belonging to a coordinate chart of the real set. -/
def orbitParam {E : Type} [TopologicalSpace E] {K : Set E}
    (e : PartialHomeomorph K OrbitPlane) (u : OrbitPlane) : E := (e.symm u).val

/-- Matrix whose two columns are the radial and axial coordinate velocities. -/
def orbitFrameColumns (r z : OrbitPlane) : OrbitPlane →L[ℝ] OrbitPlane :=
  (ContinuousLinearMap.proj (R:=ℝ) 0).smulRight r + (ContinuousLinearMap.proj (R:=ℝ) 1).smulRight z

theorem orbit_frame_basis (r z : OrbitPlane) (i : Fin 2) :
    orbitFrameColumns r z (chartBasis i) = ![r,z] i := by
  fin_cases i <;> simp [orbitFrameColumns,chartBasis,Pi.basisFun_apply]

theorem orbit_frame_continuous {X : Type} [TopologicalSpace X] (S : Set X)
    (r z : X → OrbitPlane) (hr : ContinuousOn r S) (hz : ContinuousOn z S) :
    ContinuousOn (fun x => orbitFrameColumns (r x) (z x)) S :=
  (((ContinuousLinearMap.smulRightL ℝ OrbitPlane OrbitPlane) (ContinuousLinearMap.proj 0)).continuous.comp_continuousOn hr).add
    (((ContinuousLinearMap.smulRightL ℝ OrbitPlane OrbitPlane) (ContinuousLinearMap.proj 1)).continuous.comp_continuousOn hz)

/-- Recover an actual curve velocity from its two projected coordinate
readings by differentiating the chart inverse on the curve. -/
theorem projection_chart_velocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (e : PartialHomeomorph K OrbitPlane) (L : E →L[ℝ] OrbitPlane)
    (projection : ∀ y ∈ e.source, e y = L y.val) (x : K) (hx : x ∈ e.source)
    (DF : OrbitPlane →L[ℝ] E) (dF : HasFDerivAt (orbitParam e) DF (e x)) (v : E)
    (γ : ℝ → K) (base : γ 0 = x) (vel : HasDerivAt (fun t => (γ t).val) v 0) : DF (L v) = v := by
  have cont : ContinuousAt γ 0 := Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr vel.continuousAt
  have near : ∀ᶠ t in 𝓝 0, γ t ∈ e.source := cont (e.open_source.mem_nhds (base ▸ hx))
  have chart : HasDerivAt (fun t => e (γ t)) (L v) 0 :=
    (L.hasFDerivAt.comp_hasDerivAt 0 vel).congr_of_eventuallyEq (near.mono (fun t ht => projection _ ht))
  have du := dF.comp_hasDerivAt_of_eq 0 chart (congrArg e base.symm)
  apply du.unique
  apply vel.congr_of_eventuallyEq
  filter_upwards [near] with t ht
  exact congrArg Subtype.val (e.left_inv ht)

/-- Independent ambient velocities recovered by a chart inverse give a
nonzero determinant of the projected two-column frame. -/
theorem projected_frame_nonsingular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] OrbitPlane) (DF : OrbitPlane →L[ℝ] E) (r z : E)
    (ind : LinearIndependent ℝ ![r,z]) (radial : DF (L r) = r) (axial : DF (L z) = z) :
    (orbitFrameColumns (L r) (L z)).det ≠ 0 := by
  intro zero
  have ker := LinearMap.bot_lt_ker_of_det_eq_zero (f:=(orbitFrameColumns (L r) (L z)).toLinearMap) zero
  apply not_le_of_gt ker
  intro v hv
  change orbitFrameColumns (L r) (L z) v = 0 at hv
  have eq := congrArg DF hv
  have h : ∑ i : Fin 2, v i • ![r,z] i = 0 := by
    simpa [Fin.sum_univ_two,orbitFrameColumns,radial,axial] using eq
  exact funext ((Fintype.linearIndependent_iff.mp ind) v h)

/-- Linear coordinate projections give injective derivatives of the
inverse parametrizations, even when only differentiability at the mark
is specified. -/
theorem projection_chart_derivative_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (e : PartialHomeomorph K OrbitPlane) (L : E →L[ℝ] OrbitPlane)
    (projection : ∀ y ∈ e.source, e y = L y.val) (u : OrbitPlane) (hu : u ∈ e.target)
    (DF : OrbitPlane →L[ℝ] E) (dF : HasFDerivAt (orbitParam e) DF u) : Function.Injective DF := by
  have eq : L ∘ orbitParam e =ᶠ[𝓝 u] id := (show ∀ᶠ v in 𝓝 u, v ∈ e.target from e.open_target.mem_nhds hu).mono (fun v hv =>
    (projection _ (e.map_target hv)).symm.trans (e.right_inv hv))
  have left := (L.hasFDerivAt.comp u dF).unique ((hasFDerivAt_id u).congr_of_eventuallyEq eq)
  exact (show Function.LeftInverse L DF from fun v => DFunLike.congr_fun left v).injective

/-- On the overlap of two projection charts the time map agrees locally
with the target projection applied to the ambient flow. Its target
parametrization agrees locally with the ambient image. -/
theorem projection_chart_overlap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (e g : PartialHomeomorph K OrbitPlane) (L : E →L[ℝ] OrbitPlane)
    (projection : ∀ y ∈ g.source, g y = L y.val) (T : K ≃ₜ K) (P : E → E)
    (timeMap : ∀ y : K, (T y).val = P y.val) (x : K) (hx : x ∈ e.source) (hy : T x ∈ g.source) :
    orbitChartChange e g T =ᶠ[𝓝 (e x)] L ∘ P ∘ orbitParam e ∧
    orbitParam g ∘ orbitChartChange e g T =ᶠ[𝓝 (e x)] P ∘ orbitParam e := by
  have cont := T.continuous.continuousAt.comp (e.symm.continuousAt (e.map_source hx))
  have h : T (e.symm (e x)) ∈ g.source := by rwa [e.left_inv hx]
  have near : ∀ᶠ u in 𝓝 (e x), T (e.symm u) ∈ g.source := cont (g.open_source.mem_nhds h)
  constructor
  · exact near.mono (fun u hu => (projection _ hu).trans (congrArg L (timeMap _)))
  · exact near.mono (fun u hu => (congrArg Subtype.val (g.left_inv hu)).trans (timeMap _))

end
end Ericksen.Plane
