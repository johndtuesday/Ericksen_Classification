import Ericksen.ResonantTaylorInsertion
import Ericksen.ConvergentRadialNormalSeries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

def linearInsertion {j : ℕ} (L : D →L[ℝ] D) (P : D [×j]→L[ℝ] E) : D [×j]→L[ℝ] E :=
  ∑ i : Fin j,P.compContinuousLinearMap (fun k => if k=i then L else ContinuousLinearMap.id ℝ D)

theorem linearInsertion_value {j : ℕ} (L : D →L[ℝ] D) (P : D [×j]→L[ℝ] E) (v : D) :
    homogeneousValue (linearInsertion L P) v=fderiv ℝ (homogeneousValue P) v (L v) := by
  rw [homogeneous_derivative]
  simp only [homogeneousValue,linearInsertion,ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl; intro i _
  apply congrArg P; funext k; by_cases h : k=i <;> simp [h,Function.update_apply]

def nextInsertion (N : D →L[ℝ] D →L[ℝ] D) : {j : ℕ} → (D [×j]→L[ℝ] E) → D [×(j+1)]→L[ℝ] E
  | 0,_ => 0
  | _+1,P => quadraticInsertion N P

theorem nextInsertion_value {j : ℕ} (N : D →L[ℝ] D →L[ℝ] D) (P : D [×j]→L[ℝ] E) (v : D) :
    homogeneousValue (nextInsertion N P) v=fderiv ℝ (homogeneousValue P) v (N v v) := by
  cases j with
  | zero => simp [homogeneous_derivative,nextInsertion,homogeneousValue]
  | succ j => exact quadraticInsertion_value N P v

theorem homogeneous_single_series {j : ℕ} (P : D [×j]→L[ℝ] E) :
    HasFPowerSeriesAt (homogeneousValue P) (Pi.single j P) 0 := by
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt (r:=1)
  apply HasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall (n:=j+1)
  apply HasFiniteFPowerSeriesOnBall.mk' (fun k hk => Pi.single_eq_of_ne (by omega : k≠j) _) zero_lt_one
  intro v _
  rw [zero_add,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]; rfl
  · intro k _ hk; rw [Pi.single_eq_of_ne hk]; rfl
  · simp

def finiteTransport (L : D →L[ℝ] D) (N : D →L[ℝ] D →L[ℝ] D) (p : FormalMultilinearSeries ℝ D E) (m : ℕ) :
    FormalMultilinearSeries ℝ D E :=
  ∑ j ∈ Finset.range m, (Pi.single j (linearInsertion L (p j)) + Pi.single (j+1) (nextInsertion N (p j)))

theorem finiteTransport_top (L : D →L[ℝ] D) (N : D →L[ℝ] D →L[ℝ] D) (p : FormalMultilinearSeries ℝ D E) (j : ℕ) :
    finiteTransport L N p (j+1) (j+1)=nextInsertion N (p j) := by
  unfold finiteTransport
  rw [Finset.sum_apply (j+1)]
  change (∑ k ∈ Finset.range (j+1), ((Pi.single k (linearInsertion L (p k)) : FormalMultilinearSeries ℝ D E) (j+1) +
      (Pi.single (k+1) (nextInsertion N (p k)) : FormalMultilinearSeries ℝ D E) (j+1)))=_
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_of_ne (by omega : j+1≠j),Pi.single_eq_same,zero_add]
  · intro k hk hkj
    have hk' := Finset.mem_range.mp hk
    rw [Pi.single_eq_of_ne (by omega : j+1≠k),Pi.single_eq_of_ne (by omega : j+1≠k+1),add_zero]
  · simp

/-- Exact Taylor series of the transport of a finite chart by its linear plus quadratic velocity. -/
theorem finiteTransport_series (L : D →L[ℝ] D) (N : D →L[ℝ] D →L[ℝ] D) (p : FormalMultilinearSeries ℝ D E) (m : ℕ) :
    HasFPowerSeriesAt (fun v => fderiv ℝ (p.partialSum m) v (L v+N v v)) (finiteTransport L N p m) 0 := by
  induction m with
  | zero =>
    have pz : p.partialSum 0=(fun _ => 0) := by funext v; simp [FormalMultilinearSeries.partialSum]
    simpa [finiteTransport,pz] using (hasFPowerSeriesAt_const (c:=(0:E)) (e:=(0:D)) (𝕜:=ℝ))
  | succ m ih =>
    have eq : p.partialSum (m+1)=(fun v => p.partialSum m v+homogeneousValue (p m) v) := by
      funext v; simp [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,homogeneousValue]
    have terms := (homogeneous_single_series (linearInsertion L (p m))).add (homogeneous_single_series (nextInsertion N (p m)))
    rw [finiteTransport,Finset.sum_range_succ]
    apply (ih.add terms).congr
    apply Filter.Eventually.of_forall; intro v
    have diff : DifferentiableAt ℝ (p.partialSum m) v := by
      unfold FormalMultilinearSeries.partialSum
      exact DifferentiableAt.sum (fun j _ => (homogeneous_analytic (p j) v).differentiableAt)
    rw [eq]
    dsimp only [Pi.add_apply]
    rw [(diff.hasFDerivAt.add (homogeneous_analytic (p m) v).differentiableAt.hasFDerivAt).fderiv,ContinuousLinearMap.add_apply]
    simp only [Pi.add_apply,linearInsertion_value,nextInsertion_value,map_add]

end
end Ericksen.Plane.CylinderModes
