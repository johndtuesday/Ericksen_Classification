import Ericksen.PhysicalRulingSegments
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The inverse derivative of a tangent physical direction is horizontal. The
forward derivative recovers the specified vector on the whole target germ. -/
theorem inverse_ruling_direction {X : PartialHomeomorph V V} {n D : V→V} {L : V→ℝ}
    (src : (0:V)∈X.source) (sx : ContDiffAt ℝ 3 X 0) (si : ContDiffAt ℝ 3 X.symm (X 0))
    (inj : Function.Injective (fderiv ℝ X 0)) (ch : normalChart X (n ∘ X) L 0)
    (tan : ∀ᶠ q in 𝓝 (X 0),dot (D q) (n q)=0) :
    ∀ᶠ q in 𝓝 (X 0),let z:=X.symm q; let b:=fderiv ℝ X.symm q (D q)
      X z=q ∧ fderiv ℝ X z b=D q ∧ b 0=0 := by
  have lim : Tendsto X.symm (𝓝 (X 0)) (𝓝 0):=by simpa only [X.left_inv src] using si.continuousAt.tendsto
  filter_upwards [X.open_target.mem_nhds (X.map_source src),lim.eventually (sx.eventually (by decide)),
    si.eventually (by decide),lim.eventually (clock_chart_immersion (sx.of_le (by decide)) inj),
    lim.eventually (eventually_eventually_nhds.mpr ch),tan] with q hq rx ri rank chart ht
  have back:=X.right_inv hq
  have hd := (rx.differentiableAt (by decide)).hasFDerivAt.comp q (ri.differentiableAt (by decide)).hasFDerivAt
  have eq : (fun w=>X (X.symm w)) =ᶠ[𝓝 q] id := by
    filter_upwards [X.open_target.mem_nhds hq] with w hw; exact X.right_inv hw
  have recover : fderiv ℝ X (X.symm q) (fderiv ℝ X.symm q (D q))=D q :=
    DFunLike.congr_fun (hd.unique ((hasFDerivAt_id q).congr_of_eventuallyEq eq)) (D q)
  obtain ⟨a,b,h⟩:=normal_tangent_span chart rank (show dot (D q) ((n ∘ X) (X.symm q))=0 by simpa [back] using ht)
  have vel:=ruling_horizontal_velocity (X:V→V) (X.symm q) (a,b)
  have hb:=rank (recover.trans (h.trans vel.symm))
  exact ⟨back,recover,by simpa [basisVector] using congrFun hb 0⟩

/-- Components 1 and 2 reconstruct a vector in the marked coordinate leaf. -/
theorem ruling_horizontal_components {b : V} (h : b 0=0) :
    b=b 1 • basisVector 1+b 2 • basisVector 2 := by
  ext i; fin_cases i <;> simp [basisVector,h]

/-- A nonzero horizontal vector admits a transverse coordinate axis.
The three resulting columns have zero kernel, including at either axis pivot. -/
theorem ruling_transverse_pivot {b : V} (hz : b 0=0) (hb : b≠0) :
    ∃ j : Fin 3,j≠0 ∧ ∀ w : V,w 0 • basisVector 0+w 1 • b+w 2 • basisVector j=0 → w=0 := by
  by_cases h : b 1=0
  · have ne : b 2≠0 := by intro hh; apply hb; rw [ruling_horizontal_components hz,h,hh]; simp
    refine ⟨1,by decide,?_⟩
    intro w eq
    have z (i : Fin 3):=congrFun eq i
    have wb : w 1=0 := (mul_eq_zero.mp (by simpa [basisVector] using z 2)).resolve_right ne
    ext i; fin_cases i <;> first | exact wb | simpa [basisVector,wb] using z 0 | simpa [basisVector,wb] using z 1
  · refine ⟨2,by decide,?_⟩
    intro w eq
    have z (i : Fin 3):=congrFun eq i
    have wb : w 1=0 := (mul_eq_zero.mp (by simpa [basisVector] using z 1)).resolve_right h
    ext i; fin_cases i <;> first | exact wb | simpa [basisVector,wb] using z 0 | simpa [basisVector,wb] using z 2

end
end Ericksen.Repeated
