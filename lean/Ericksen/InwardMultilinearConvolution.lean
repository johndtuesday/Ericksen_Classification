import Ericksen.InwardScalarCoefficients

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology Finset Asymptotics
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A monomial has precisely one potentially nonzero ordinary coefficient. -/
theorem inward_power_monomial (d : ℕ) (v : F) :
    InwardPower (fun t : ℝ => t^d • v) (fun n => if d=n then v else 0) := by
  apply Eventually.of_forall
  intro t
  simpa [eq_comm] using (hasSum_single (f:=fun n : ℕ => t^n • (if d=n then v else 0)) d
    (fun n hn => by simp [Ne.symm hn]))

/-- A tuple of analytic curves has the componentwise ordinary coefficients. -/
theorem inward_power_tuple {m : ℕ} {f : Fin m → ℝ → E} {a : Fin m → ℕ → E}
    (h : ∀ i,InwardPower (f i) (a i)) :
    InwardPower (fun t i => f i t) (fun n i => a i n) := by
  filter_upwards [Filter.eventually_all.mpr h] with t ht
  exact (Pi.hasSum.mpr ht)

/-- Jets of two curves agree to the same order after application of a locally
Lipschitz map, when both approach the same base value. -/
theorem inward_map_jet_order {P : E → F} {y : E} (ap : AnalyticAt ℝ P y)
    {f g : ℝ → E} (hf : Tendsto f (𝓝 0) (𝓝 y)) (hg : Tendsto g (𝓝 0) (𝓝 y)) {k : ℕ}
    (rem : jetOrder (fun t => f t-g t) k) : jetOrder (fun t => P (f t)-P (g t)) k := by
  obtain ⟨K,U,Uo,lip⟩ := ap.hasStrictFDerivAt.exists_lipschitzOnWith
  apply Asymptotics.IsBigO.trans (g:=fun t => f t-g t) _ rem
  apply isBigO_iff.mpr
  exact ⟨K, (hf.eventually Uo).and (hg.eventually Uo) |>.mono fun t ht =>
    lipschitzOnWith_iff_norm_sub_le.mp lip ht.1 ht.2⟩

/-- Finite Taylor polynomials in each slot expand over all functions assigning an
order to each slot; the scalar power is the sum of these orders. -/
theorem inward_truncated_multilinear {m : ℕ} (P : E [×m]→L[ℝ] F) (a : Fin m → ℕ → E) (k : ℕ) (t : ℝ) :
    P (fun i => ∑ j : Fin (k+1), t^j.val • a i j) =
      ∑ v : Fin m → Fin (k+1), t^(∑ i,(v i).val) • P (fun i => a i (v i)) := by
  rw [show (P (fun i => ∑ j : Fin (k+1), t^j.val • a i j)) = _ from
    P.toMultilinearMap.map_sum (fun i (j : Fin (k+1)) => t^j.val • a i j)]
  apply sum_congr rfl
  intro v _
  change P (fun i => t^(v i).val • a i (v i))=_
  rw [P.map_smul_univ,Finset.prod_pow_eq_pow_sum]

/-- The exact coefficient of a continuous multilinear expression is the finite
convolution of the input Taylor coefficients over all weak distributions of its order. -/
theorem inward_multilinear_coefficient {m : ℕ} (P : E [×m]→L[ℝ] F)
    {f : Fin m → ℝ → E} {a : Fin m → ℕ → E} (h : ∀ i,InwardPower (f i) (a i))
    {b : ℕ → F} (out : InwardPower (fun t => P (fun i => f i t)) b) (k : ℕ) :
    b k=∑ v : Fin m → Fin (k+1), if ∑ i,(v i).val=k then P (fun i => a i (v i)) else 0 := by
  classical
  let p := inwardOrdinarySeries (fun n i => a i n)
  let f₀ := fun t i => f i t
  let g := p.partialSum (k+1)
  have hp := inward_power_iff.mp (inward_power_tuple h)
  have rem : jetOrder (fun t => f₀ t-g t) (k+1) := by
    simpa only [jetOrder,zero_add,f₀,g,p] using hp.isBigO_sub_partialSum_pow (k+1)
  have expand (t : ℝ) : g t=fun i => ∑ j : Fin (k+1), t^j.val • a i j := by
    funext i
    simp [g,p,FormalMultilinearSeries.partialSum,inwardOrdinarySeries,Finset.sum_apply,Fin.sum_univ_eq_sum_range]
    exact (Fin.sum_univ_eq_sum_range (fun j => t^j • a i j) _).symm
  have at0 : g 0=f₀ 0 := by
    have eq := hp.coeff_zero (fun _ => 1)
    rw [expand]
    funext i
    simpa [f₀,inwardOrdinarySeries,Fin.sum_univ_succ,zero_pow_eq] using congrFun eq i
  have hg : ContinuousAt g 0 := (chartTruncate_series p (k+1)).analyticAt.continuousAt
  have diff := inward_map_jet_order (P.analyticAt (x:=f₀ 0)) hp.analyticAt.continuousAt.tendsto
    (at0 ▸ hg.tendsto : Tendsto g (𝓝 0) (𝓝 (f₀ 0))) rem
  let d := fun (v : Fin m → Fin (k+1)) => ∑ i,(v i).val
  let c := fun (v : Fin m → Fin (k+1)) => P (fun i => a i (v i))
  have poly := inward_power_sum (Finset.univ : Finset (Fin m → Fin (k+1))) (fun v _ => inward_power_monomial (d v) (c v))
  have totals : InwardPower (fun t => P (g t)) (fun n => ∑ v, if d v=n then c v else 0) := by
    simpa only [expand,inward_truncated_multilinear,d,c] using poly
  have zero := taylor_below_order (inward_power_iff.mp (inward_power_sub out totals)) diff k (by omega) 1
  exact sub_eq_zero.mp (by simpa [inwardOrdinarySeries,d,c] using zero)

/-- A multilinear combination is analytic and its complete coefficient sequence is the
finite convolution at each order, without requiring a separately supplied output expansion. -/
theorem inward_multilinear_power [CompleteSpace E] [CompleteSpace F] {m : ℕ} (P : E [×m]→L[ℝ] F)
    {f : Fin m → ℝ → E} {a : Fin m → ℕ → E} (h : ∀ i,InwardPower (f i) (a i)) :
    InwardPower (fun t => P (fun i => f i t))
      (fun k => ∑ v : Fin m → Fin (k+1), if ∑ i,(v i).val=k then P (fun i => a i (v i)) else 0) := by
  obtain ⟨q,hq⟩ := P.analyticAt.comp (inward_power_iff.mp (inward_power_tuple h)).analyticAt
  have pow : InwardPower (fun t => P (fun i => f i t)) q.coeff := by
    simpa [InwardPower,Function.comp_def] using hasFPowerSeriesAt_iff.mp hq
  exact (funext (inward_multilinear_coefficient P h pow)) ▸ pow

end
end Ericksen.Plane.CylinderModes
