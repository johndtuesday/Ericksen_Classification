import Ericksen.AlignmentTranslationZero
import Ericksen.AlignmentIncidence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Inverting a chart interchanges the two matched velocities, at an arbitrary
common rate, on the original spatial neighborhood. -/
theorem alignment_inverse_match (c : Chart) {k : ℝ} (D Y : Generator k)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (D.field x)=Y.field (placed c x)) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),fderiv ℝ (inverseCoord c) y (Y.field y)=D.field (inverseCoord c y) := by
  let G:=inverseCoord c
  have mem:=c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have tend:=(c.smoothInverse.contDiffAt mem).continuousAt.tendsto
  have left : G (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  change Tendsto G _ (𝓝 (G (placed c c.base.coords))) at tend;rw [left] at tend
  filter_upwards [mem,tend.eventually push] with y hy h
  have back : placed c (G y)=y:=congrArg Current.coords (c.rightInv _ hy)
  rw [back] at h
  rw [←h,←mat_action,←mat_action,mulVec_mulVec,mul_eq_one_comm.mp (chart_forward_inverse_matrix c hy),one_mulVec]

/-- Differentiating both moving Gram frames cancels the common dilation terms. Each signed director then rotates with its own Euclidean skew map. -/
theorem similarity_moving_columns (ψ : V → V) (x : V) (reg : ContDiffAt ℝ 2 ψ x)
    {k : ℝ} (t s : Generator k) (matchField : ∀ᶠ z in 𝓝 x,fderiv ℝ ψ z (t.field z)=s.field (ψ z))
    (d : V) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (E A : Fin 3 → V → V) (re : ∀ j,DifferentiableAt ℝ (E j) x)
    (ra : ∀ j,DifferentiableAt ℝ (A j) x)
    (metric : ∀ᶠ z in 𝓝 x,gram (fun i=>E i z) d ∧ gram (fun i=>A i z) (fun _=>1))
    (col : ∀ i,A i =ᶠ[𝓝 x] fun z=>fderiv ℝ ψ z (E i z)) :
    ∀ i,fderiv ℝ (E i) x (t.field x)=t.rotation (E i x) ∧
      fderiv ℝ (A i) x (t.field x)=s.rotation (A i x) := by
  let D:=fderiv ℝ ψ x
  let Z i:=fderiv ℝ (E i) x (t.field x)-t.rotation (E i x)
  have val (i) : D (E i x)=A i x := (col i).self_of_nhds.symm
  have jac:=(reg.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have errors (i) : D (Z i)=fderiv ℝ (A i) x (t.field x)-s.rotation (A i x) := by
    have lhs:=jac.hasFDerivAt.clm_apply (similarity_field_derivative t x)
    have rhs:=(similarity_field_derivative s (ψ x)).comp x (reg.differentiableAt (by norm_num)).hasFDerivAt
    change (fun z=>fderiv ℝ ψ z (t.field z)) =ᶠ[𝓝 x] s.field ∘ ψ at matchField
    have raw:=DFunLike.congr_fun (lhs.fderiv.symm.trans (matchField.fderiv_eq.trans rhs.fderiv)) (E i x)
    change D (k • E i x+t.rotation (E i x))+fderiv ℝ (fderiv ℝ ψ) x (E i x) (t.field x)=
      k • D (E i x)+s.rotation (D (E i x)) at raw
    rw [map_add,map_smul,reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) (E i x) (t.field x)] at raw
    have eq : fderiv ℝ (fderiv ℝ ψ) x (t.field x) (E i x)+D (t.rotation (E i x))=s.rotation (A i x) := by
      rw [←val];linear_combination (norm := abel) raw
    have diff:=(jac.hasFDerivAt.clm_apply (re i).hasFDerivAt).congr_of_eventuallyEq (col i)
    have acted:=DFunLike.congr_fun diff.fderiv (t.field x)
    change fderiv ℝ (A i) x (t.field x)=D (fderiv ℝ (E i) x (t.field x))+
      fderiv ℝ (fderiv ℝ ψ) x (t.field x) (E i x) at acted
    dsimp only [Z]; rw [map_sub,acted,←eq]; abel
  have skew (F : Fin 3 → V → V) (w : V) (rot : Generator k) (dr : ∀ j,DifferentiableAt ℝ (F j) x)
      (g : ∀ᶠ z in 𝓝 x,gram (fun i=>F i z) w) (i j : Fin 3) :
      dot (fderiv ℝ (F i) x (t.field x)-rot.rotation (F i x)) (F j x)+
      dot (F i x) (fderiv ℝ (F j) x (t.field x)-rot.rotation (F j x))=0 := by
    have a:=gram_direction_skew F w x (t.field x) dr g i j
    have b:=rot.skew (F i x) (F j x)
    change dotProduct _ _ + dotProduct _ _ = 0 at a b ⊢
    rw [sub_dotProduct,dotProduct_sub]; linarith
  have z:=paired_column_error_zero d pos inj D (fun i=>E i x) (fun i=>A i x) Z val
    metric.self_of_nhds.1 metric.self_of_nhds.2
    (skew E d t re (metric.mono fun _ h=>h.1))
    (fun i j=>by rw [errors,errors]; exact skew A _ s ra (metric.mono fun _ h=>h.2) i j)
  intro i
  exact ⟨sub_eq_zero.mp (z i),sub_eq_zero.mp (by rw [←errors,z,map_zero])⟩

/-- A matched local similarity preserves the signed principal directions.
The inverse deformation carries them to a unit material frame. -/
theorem physical_similarity_director_rates {d : V} (f : BasedFrame d) {k : ℝ} (s t : Generator k)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (i : Fin 3) : fderiv ℝ (eigenFrame d f.axes i) f.point (t.field f.point)=t.rotation (eigenFrame d f.axes i f.point) ∧
      fderiv ℝ (fun z=>materialColumns f z i) f.point (t.field f.point)=s.rotation (materialColumns f f.point i) := by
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
  have moves := similarity_moving_columns ψ f.point smooth t s (alignment_inverse_match f.chart s t push) d pos inj E A
    (fun j => (h.he _ mark j).differentiableAt (by simp))
    (fun j => ((smooth.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl).clm_apply
      ((h.he _ mark j).differentiableAt (by simp))) grams (fun _ => Filter.EventuallyEq.rfl)
  exact moves i

/-- In the signed spatial ruler the Lie bracket with the matched similarity is the common rate times the director. -/
theorem physical_similarity_frame_bracket {d : V} (f : BasedFrame d) {k : ℝ} (s t : Generator k)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (i : Fin 3) : bracket (eigenFrame d f.axes i) t.field f.point = k • eigenFrame d f.axes i f.point := by
  let E:=eigenFrame d f.axes
  have moves:=physical_similarity_director_rates f s t pos inj push
  unfold bracket
  rw [(similarity_field_derivative t f.point).fderiv,(moves i).1]
  change k • E i f.point+t.rotation (E i f.point)-t.rotation (E i f.point)=_
  abel

/-- Preservation of the actual principal directions holds as a germ on the
target, obtained by moving the mark of the same chart and frame. -/
theorem physical_similarity_bracket_germ {d : V} (f : BasedFrame d) {k : ℝ} (s t : Generator k)
    (pos : ∀ i,0 < d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    ∀ᶠ z in 𝓝 f.point,∀ j,bracket (eigenFrame d f.axes j) t.field z = k • eigenFrame d f.axes j z := by
  let c := f.chart
  have mem := c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords) := by
    rw [←base]; exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  filter_upwards [lim.eventually (based_meridian_rebase f),lim.eventually (eventually_eventually_nhds.mpr push),
    c.openTarget.mem_nhds mem] with z available ps inside
  obtain ⟨_,g,eq,axes⟩ := available
  have p : g.point=z := by rw [BasedFrame.point,eq]; exact congrArg Current.coords (c.rightInv _ inside)
  have gp : ∀ᶠ x in 𝓝 g.chart.base.coords,fderiv ℝ (placed g.chart) x (s.field x)=t.field (placed g.chart x) := by
    rw [eq]; exact ps
  intro j
  simpa only [axes,p] using physical_similarity_frame_bracket g s t pos inj gp j

end
end Ericksen.Plane.Dilation
