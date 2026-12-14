import Ericksen.MeridianDirectionalJet

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility

/-- Spatial state and rigid-motion components read in one fixed signed
principal frame, with its target Cartesian coordinates as independent variables. -/
def chartMeridianState {d : V} (f : BasedFrame d) : V → Vec 17 :=
  let E := eigenFrame d f.axes
  state17 E (measured E d)

def chartMeridianVelocity {d : V} (f : BasedFrame d) (t : Generator 0) (x : V) : V :=
  rulerCoords d (fun i => eigenFrame d f.axes i x) (t.field x)

/-- The original physical chart determines both readings smoothly near its mark. -/
theorem chart_meridian_regularity {d : V} (f : BasedFrame d) (t : Generator 0)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d) :
    ContDiffAt ℝ 2 (chartMeridianState f) f.point ∧ ContDiffAt ℝ 2 (chartMeridianVelocity f t) f.point := by
  obtain ⟨_,mark,_,_,h⟩ := f.system pos inj
  refine ⟨(h.state_smooth mark).of_le (by decide),contDiffAt_pi.mpr fun k => ?_⟩
  have rigid : ContDiff ℝ 2 t.field := by
    change ContDiff ℝ 2 (fun x : V => (0:ℝ) • x + t.rotation x + t.translation)
    simpa only [zero_smul,zero_add] using (t.rotation.contDiff.add (contDiff_const (c:=t.translation)) : ContDiff ℝ 2 _)
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro a _
  exact (contDiffAt_pi.mp rigid.contDiffAt a).mul ((contDiffAt_pi.mp (h.he _ mark k) a).of_le (by decide))

/-- A matched local rigid motion preserves the signed principal directions.
The inverse deformation carries them to a unit material frame. -/
theorem matched_chart_frame_bracket {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (i : Fin 3) : bracket (eigenFrame d f.axes i) t.field f.point = 0 := by
  obtain ⟨U,mark,sub,spec,h⟩ := f.system pos inj
  let E := eigenFrame d f.axes
  let ψ := inverseCoord f.chart
  let A := fun i z => fderiv ℝ ψ z (E i z)
  have smooth : ContDiffAt ℝ 2 ψ f.point :=
    (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (sub mark))).of_le (by decide)
  have grams : ∀ᶠ z in 𝓝 f.point,gram (fun j => E j z) d ∧ gram (fun j => A j z) (fun _ => 1) := by
    filter_upwards [h.op.mem_nhds mark] with z hz
    have gz := chart_grams f.chart d pos f.axes (sub hz) (spec z hz).1 (spec z hz).2
    have diff := (f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (sub hz))).differentiableAt (by simp)
    have eq (j : Fin 3) : A j z = fun a => velocity E (fun b q => ψ q b) j a z := by
      funext a; exact DFunLike.congr_fun ((hasFDerivAt_pi'.mp diff.hasFDerivAt a).fderiv.symm) (E j z)
    simpa only [eq] using gz
  have moves := matched_moving_columns ψ f.point smooth t s (inverse_push_germ f.chart s t push) d pos inj E A
    (fun j => (h.he _ mark j).differentiableAt (by simp))
    (fun j => ((smooth.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply
      ((h.he _ mark j).differentiableAt (by simp))) grams (fun _ => Filter.EventuallyEq.rfl)
  have rigid : fderiv ℝ t.field f.point=t.rotation := by
    have eq : t.field = fun x : V => t.rotation x+t.translation := by funext x; simp [Generator.field]
    rw [eq,(t.rotation.hasFDerivAt.add_const t.translation).fderiv]
  exact sub_eq_zero.mpr (rigid ▸ (moves i).1.symm)

/-- Both raw directional jets are consequences of the determining equations
and the matched rigid motion on this chart. The coefficients are calculated
from the actual velocity and the spatial Gram matrix. -/
theorem chart_meridian_frame_jets {d : V} (f : BasedFrame d) (s t : Generator 0)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (i : Fin 3) :
    let E := eigenFrame d f.axes
    let u := chartMeridianVelocity f t
    (∀ j,fderiv ℝ (chartMeridianState f) f.point (E i f.point) j = determining d i f.state j) ∧
    (∀ k,fderiv ℝ u f.point (E i f.point) k = ∑ a,u f.point a * coeff (brackets f.state) a i k) := by
  intro E u
  obtain ⟨U,mark,sub,spec,h⟩ := f.system pos inj
  have grams (z) (hz : z ∈ U) := (chart_grams f.chart d pos f.axes (sub hz) (spec z hz).1 (spec z hz).2).1
  have independent : LinearIndependent ℝ (fun j => E j f.point) := by
    apply Fintype.linearIndependent_iff.mpr
    intro v hv j
    exact congrFun ((basis_tests (grams _ mark) (fun k => (pos k).ne')).1 v
      (fun a => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hv a)) j
  have coords : t.field =ᶠ[𝓝 f.point] assemble E u := Filter.mem_of_superset (h.op.mem_nhds mark) fun z hz =>
    (ruler_expansion d _ (grams z hz) (fun j => (pos j).ne') (t.field z)).symm
  have reg := chart_meridian_regularity f t pos inj
  have steps := preserved_frame_component_jet E u t.field f.point i
    (fun a k => coeff (brackets f.state) a i k) (fun j => (h.he _ mark j).differentiableAt (by simp))
    (fun k => (contDiffAt_pi.mp reg.2 k).differentiableAt (by decide)) independent coords
    (matched_chart_frame_bracket f s t pos inj push i) (fun a => measured_brackets E d (fun k => (pos k).ne') _ (grams _ mark) a i)
  have entry {n : ℕ} (F : V → Vec n) (hd : DifferentiableAt ℝ F f.point) (j : Fin n) :
      fderiv ℝ F f.point (E i f.point) j = fderiv ℝ (fun z => F z j) f.point (E i f.point) :=
    DFunLike.congr_fun ((hasFDerivAt_pi'.mp hd.hasFDerivAt j).fderiv.symm) _
  exact ⟨fun j => (entry _ (reg.1.differentiableAt (by decide)) j).trans (h.follows_circuit _ mark i j),
    fun k => (entry _ (reg.2.differentiableAt (by decide)) k).trans (steps k)⟩

end
end Ericksen.Plane
