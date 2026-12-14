import Ericksen.NetLogCommutators
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The Lamé length of the normal coordinate, used as the lapse on its leaves. -/
def netLapse (L : Fin 3 → V → ℝ) (n : Fin 3) (y : V) := Real.exp (L n y)

/-- The principal shape eigenvalue in the leaf direction j, as an actual
normal derivative of its logarithmic coordinate length. -/
def netShapeRate (L : Fin 3 → V → ℝ) (n j : Fin 3) (y : V) := netD L n (L j) y

/-- The off-diagonal entries of the measured bend matrix are exactly the
logarithmic length derivatives, without using the zero-sum normalization. -/
theorem net_log_offdiag (L : Fin 3 → V → ℝ) (y : V) {i j : Fin 3} (ne : i≠j) :
    netLogRows (netBends L y) i j=netD L i (L j) y := by
  fin_cases i <;> fin_cases j <;> simp_all [netLogRows,netBends]

/-- A first derivative of an off-diagonal logarithmic length reading is
the corresponding linear combination of the derivatives of the six bends. -/
theorem net_log_offdiag_jet {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y)
    (a : Fin 3) {i j : Fin 3} (ne : i≠j) :
    netLogRows (fun m=>netD L a (fun z=>netBends L z m) y) i j =
      netD L a (fun z=>netD L i (L j) z) y := by
  rw [←net_log_row_derivative reg]
  simp_rw [net_log_offdiag _ _ ne]

/-- Converting a frame derivative back to the coordinate derivative multiplies
by the positive Lamé length, without a differentiability requirement. -/
theorem net_pd_from_frame (L : Fin 3 → V → ℝ) (i : Fin 3) (g : V → ℝ) (y : V) :
    pd i g y=netLapse L i y*netD L i g y := by
  rw [netD_eq,netLapse,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- The actual lapse derivative in any unit coordinate direction. -/
theorem net_lapse_first {L : Fin 3 → V → ℝ} {y : V} (i n : Fin 3) (h : DifferentiableAt ℝ (L n) y) :
    netD L i (netLapse L n) y=netLapse L n y*netD L i (L n) y := by
  unfold netD along netLapse
  rw [h.hasFDerivAt.exp.fderiv]; rfl

/-- The second frame derivative of the lapse includes the product of the two
first logarithmic readings. Both directional fields vary in the physical chart. -/
theorem net_lapse_second {L : Fin 3 → V → ℝ} {y : V}
    (near : ∀ᶠ z in 𝓝 y,∀ i,ContDiffAt ℝ ∞ (L i) z) (i j n : Fin 3) :
    netD L i (netD L j (netLapse L n)) y = netLapse L n y*
      (netD L i (L n) y*netD L j (L n) y+netD L i (netD L j (L n)) y) := by
  have eq : netD L j (netLapse L n) =ᶠ[𝓝 y] (fun z=>netLapse L n z*netD L j (L n) z) := near.mono fun z hz => net_lapse_first j n ((hz n).differentiableAt (by decide))
  have rr := near.self_of_nhds
  have sr : ContDiffAt ℝ ∞ (netD L j (L n)) y := by
    simp_rw [funext (netD_eq L j (L n))]
    exact (rr j).neg.exp.mul (pd_smooth (rr n) j)
  have dl : DifferentiableAt ℝ (netLapse L n) y := ((rr n).exp).differentiableAt (by decide)
  have prod := (dl.hasFDerivAt.mul (sr.differentiableAt (by decide)).hasFDerivAt).fderiv
  change fderiv ℝ _ y (netFrameField L i y)=_
  rw [eq.fderiv_eq,prod]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change netLapse L n y*netD L i (netD L j (L n)) y +
    netD L j (L n) y*netD L i (netLapse L n) y=_
  rw [net_lapse_first _ _ ((rr n).differentiableAt (by decide))]
  ring
end
end Ericksen.OneTwist
