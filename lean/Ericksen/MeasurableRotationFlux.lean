import Ericksen.GlobalRangeLiouville

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane
open scoped ContDiff
noncomputable section

open MeasureTheory Ericksen.Plane.RadialLift

/-- Measurability of the four coefficient entries after radial lifting. -/
def measurableLiftEntries (A : P→Fin 2→Fin 2→ℝ) : Prop :=
  ∀ i j,AEStronglyMeasurable (fun p : Space=>A ![radius p.1,p.2] i j) volume

/-- Borel quotient coefficients give measurable lifted entries. -/
theorem measurable_radial_entries {A : P→Fin 2→Fin 2→ℝ} (meas : ∀ i j,Measurable (fun y=>A y i j)) :
    measurableLiftEntries A := by
  have c : Continuous (fun p : Space=>(![radius p.1,p.2]:P)) := by apply continuous_pi;intro i;fin_cases i <;> simp [radius] <;> fun_prop
  exact fun i j=>((meas i j).comp c.measurable).aestronglyMeasurable

/-- The lifted coefficient sends every measurable Cartesian field to a measurable flux. -/
theorem measurable_lift_action {A : P→Fin 2→Fin 2→ℝ} (meas : measurableLiftEntries A)
    {D : Space→Space} (md : AEStronglyMeasurable D volume) :
    AEStronglyMeasurable (fun p=>liftedCoefficient A p (D p)) volume := by
  have mi (i : Fin 4) : AEStronglyMeasurable (fun p=> (D p).1 i) volume :=
    ((continuous_apply i).comp continuous_fst).comp_aestronglyMeasurable md
  have mz := continuous_snd.comp_aestronglyMeasurable md
  have n (i : Fin 4) : AEStronglyMeasurable (fun p : Space=>direction p.1 i) volume := by
    unfold direction radius;apply Measurable.aestronglyMeasurable;fun_prop
  have mhor : AEStronglyMeasurable (fun p : Space=>fun i : Fin 4=>
    A ![radius p.1,p.2] 0 0*(D p).1 i+A ![radius p.1,p.2] 0 1*(D p).2*direction p.1 i) volume :=
    (aemeasurable_pi_iff.mpr fun i=>(((meas 0 0).mul (mi i)).add (((meas 0 1).mul mz).mul (n i))).aemeasurable).aestronglyMeasurable
  exact mhor.prodMk (((meas 1 0).mul (Finset.aestronglyMeasurable_sum _ fun i _=>(n i).mul (mi i))).add ((meas 1 1).mul mz))

/-- No derivative of the mobility enters measurability of the physical flux. -/
theorem measurable_radial_flux {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} (meas : measurableLiftEntries A)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) : AEStronglyMeasurable (constitutiveField A ψ) volume :=
  measurable_lift_action meas (gradient_aestronglyMeasurable reg)

/-- A bounded measurable mobility and C/r phase gradient yield locally
square-integrable five-dimensional flux, including neighborhoods of the axis. -/
theorem measurable_flux_local_energy {A : P→Fin 2→Fin 2→ℝ} {ψ : P→ℝ} {H C : ℝ}
    (meas : measurableLiftEntries A) (hH : 0≤H) (bound : ∀ y : P,0<y 0 → ∀ i j,|A y i j|≤H)
    (reg : ContDiffOn ℝ 2 ψ {y | 0<y 0}) (grad : halfPlaneGradientBound ψ C)
    {K : Set Space} (hk : IsCompact K) :
    IntegrableOn (fun p=>pairing (constitutiveField A ψ p) (constitutiveField A ψ p)) K := by
  have J:=measurable_radial_flux meas reg
  have cp : Continuous (fun z : Space×Space=>pairing z.1 z.2):=by unfold pairing;fun_prop
  apply ((inverse_radius_square_locally hk).const_mul (4*H^2*C^2)).mono' (cp.comp_aestronglyMeasurable (J.prodMk J)).restrict
  filter_upwards [ae_restrict_of_ae ae_positive_radius] with p hp
  have op : IsOpen {y : P | 0<y 0}:=isOpen_lt continuous_const (continuous_apply _)
  have h:=lifted_flux_square_bound A ψ p.1 p.2 hp ((reg.contDiffAt (op.mem_nhds hp)).differentiableAt (by decide))
    hH (bound _ hp) grad
  rw [Real.norm_eq_abs,abs_of_nonneg (pairing_nonneg _)]
  simpa [div_eq_mul_inv,mul_pow,mul_assoc] using h

end
end Ericksen.Variable
