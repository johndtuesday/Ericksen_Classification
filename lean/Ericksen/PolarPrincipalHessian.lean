import Ericksen.PolarPhysicalTwistEstimates

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Frame Phase Matrix CylinderModes

/-- The actual placement Hessian paired with the stretched image of
director i, with material input directions j and k. This is lᵢ Hⁱⱼₖ. -/
def stretchHessian {d : V} (f : BasedFrame d) (i j k : Fin 3) : ℝ :=
  let x := f.chart.base.coords
  let F := placed f.chart
  let e := fun a => poleDirector f a x
  dotProduct (fderiv ℝ F x (e i)) (fderiv ℝ (fderiv ℝ F) x (e j) (e k))

/-- The two material input indices of the physical weighted Hessian commute. -/
theorem stretch_hessian_symmetric {d : V} (f : BasedFrame d) (i j k : Fin 3) :
    stretchHessian f i j k = stretchHessian f i k j := by
  have reg : ContDiffAt ℝ 2 (placed f.chart) f.chart.base.coords :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  dsimp only [stretchHessian]
  rw [reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) (poleDirector f j _) (poleDirector f k _)]

/-- The derivative images of the same signed director fields have the
constant diagonal stretch Gram on a material neighborhood. -/
theorem pole_stretched_gram_germ {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) : ∀ᶠ x in 𝓝 f.chart.base.coords,
    gram (fun i => fderiv ℝ (placed f.chart) x (poleDirector f i x)) d := by
  filter_upwards [based_meridian_rebase f] with x h
  obtain ⟨hx, g, ch, axes⟩ := h
  have eq (i) : materialColumns g g.point i = poleDirector f i x := by
    simp only [poleDirector, materialColumns, BasedFrame.point, ch, axes]; rfl
  have h := (marked_director_grams g pos inj).2
  simpa only [eq, ch] using h

/-- Differentiating the stretched and unit frame pairings gives the
spectral gap times the true director connection. This equality includes
the diagonal case and keeps the orientation of the given signed frame. -/
theorem pole_connection_hessian {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (i j k : Fin 3) :
    let x := f.chart.base.coords
    (d i - d j) * dotProduct (fderiv ℝ (poleDirector f i) x (poleDirector f k x)) (poleDirector f j x) =
      stretchHessian f j k i + stretchHessian f i k j := by
  intro x
  let F := placed f.chart
  let e := poleDirector f
  let A := fderiv ℝ F x
  let v := e k x
  let b := fun a z => fderiv ℝ F z (e a z)
  have reg : ContDiffAt ℝ 2 F x :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)
  have dj := (reg.fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have de (a) := pole_director_differentiable pos inj f a
  have db (a) : DifferentiableAt ℝ (b a) x := dj.clm_apply (de a)
  have dbv (a) : fderiv ℝ (b a) x v = A (fderiv ℝ (e a) x v) + fderiv ℝ (fderiv ℝ F) x v (e a x) :=
    DFunLike.congr_fun (fderiv_clm_apply dj (de a)) v
  have pairing (a) (w : V) : dotProduct (A (e a x)) (A w) = d a * dotProduct w (e a x) := by
    rw [← marked_strain_pairing f (e a x) w, dotProduct_comm]
    exact marked_strain_components f pos inj w a
  have metric : (fun z => dot (b i z) (b j z)) =ᶠ[𝓝 x] fun _ => if i = j then d i else 0 :=
    (pole_stretched_gram_germ f pos inj).mono fun _ g => g i j
  have diff := Tilt.dot_derivative (fun _ => v) _ _ (db i) (db j)
  change fderiv ℝ _ x v = _ at diff
  rw [metric.fderiv_eq, fderiv_const] at diff
  change 0 = dotProduct (fderiv ℝ (b i) x v) (A (e j x)) + dotProduct (A (e i x)) (fderiv ℝ (b j) x v) at diff
  rw [dbv, dbv, add_dotProduct, dotProduct_add, dotProduct_comm (A (fderiv ℝ (e i) x v)),
    pairing, pairing, dotProduct_comm (fderiv ℝ (fderiv ℝ F) x v (e i x))] at diff
  have skew := pole_director_connection_skew pos inj f i j v
  change dotProduct (fderiv ℝ (e i) x v) (e j x) + dotProduct (e i x) (fderiv ℝ (e j) x v) = 0 at skew
  rw [dotProduct_comm (e i x)] at skew
  change (d i - d j) * dotProduct (fderiv ℝ (e i) x v) (e j x) =
    dotProduct (A (e j x)) (fderiv ℝ (fderiv ℝ F) x v (e i x)) +
    dotProduct (A (e i x)) (fderiv ℝ (fderiv ℝ F) x v (e j x))
  linear_combination d i * skew + diff

/-- A repeated principal label in the output and one input of the
weighted placement Hessian gives zero for every remaining input. -/
theorem pole_hessian_repeated {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i)
    (inj : Function.Injective d) (i k : Fin 3) : stretchHessian f i k i = 0 := by
  have h := pole_connection_hessian f pos inj i i k
  simp only [sub_self, zero_mul] at h
  linarith

end
end Ericksen.Plane.Dilation
