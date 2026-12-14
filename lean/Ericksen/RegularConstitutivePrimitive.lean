import Ericksen.RegularPhysicalForceProfiles

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
open MeasureTheory
noncomputable section

/-- Integrate a scalar coefficient that is continuously differentiable
only near the measured value. The primitive is based at that value. -/
theorem local_coefficient_integral {h : ℝ → ℝ} {s : ℝ} (sh : ContDiffAt ℝ 1 h s) :
    ∃ P : ℝ → ℝ, P s = 0 ∧ ∀ᶠ t in 𝓝 s, HasDerivAt P (h t) t := by
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp (sh.eventually (by decide))
  let U := Metric.ball s r
  have sc (t : ℝ) (ht : t ∈ U) : ContDiffAt ℝ 1 h t := sub ht
  have cc : ContinuousOn h U := fun t ht => (sc t ht).continuousAt.continuousWithinAt
  refine ⟨fun t => ∫ v in s..t, h v, by simp, ?_⟩
  filter_upwards [Metric.ball_mem_nhds s pos] with t ht
  exact intervalIntegral.integral_hasDerivAt_right
    (cc.mono ((convex_ball s r).ordConnected.uIcc_subset (Metric.mem_ball_self pos) ht)).intervalIntegrable
    (cc.stronglyMeasurableAtFilter Metric.isOpen_ball t ht) (sc t ht).continuousAt

/-- A regular physical profile germ has a pressure for any two C²
one-variable stress weights. The signed inverse-strain coefficient is
included in the argument. -/
theorem weighted_profile_pressure {c : Chart} {z : V} (hz : z ∈ c.target)
    {u : V → ℝ} {D f g a b : ℝ → ℝ} (su : ContDiffAt ℝ ∞ u z)
    (sd : ContDiffAt ℝ ∞ D (u z)) (sf : ContDiffAt ℝ ∞ f (u z)) (sg : ContDiffAt ℝ ∞ g (u z))
    (sa : ContDiffAt ℝ 2 a (u z)) (sb : ContDiffAt ℝ 2 b (u z)) (nz : D (u z) ≠ 0)
    (law : ∀ᶠ y in 𝓝 z, (spatialB c y).det = 1 ∧
      (spatialB c y).mulVec (invariantGradient u y) = D (u y) • invariantGradient u y ∧
      divergence (spatialB c) y = f (u y) • invariantGradient u y ∧
      divergence (fun x => (spatialB c x).adjugate) y = g (u y) • invariantGradient u y) :
    ∃ p : V → ℝ, p z = 0 ∧
      pressureBalances (fun y => a (u y) • spatialB c y + b (u y) • (spatialB c y).adjugate) p z := by
  let h := fun t => a t * f t + b t * g t + (deriv a t * D t + deriv b t * (D t)⁻¹)
  have der {v : ℝ → ℝ} (reg : ContDiffAt ℝ 2 v (u z)) : ContDiffAt ℝ 1 (deriv v) (u z) :=
    (reg.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have sh : ContDiffAt ℝ 1 h (u z) :=
    (((sa.of_le (by decide)).mul (sf.of_le (by decide))).add ((sb.of_le (by decide)).mul (sg.of_le (by decide)))).add
      (((der sa).mul (sd.of_le (by decide))).add ((der sb).mul ((sd.inv nz).of_le (by decide))))
  obtain ⟨P,base,prim⟩ := local_coefficient_integral sh
  refine ⟨P ∘ u,base,?_⟩
  filter_upwards [law,c.openTarget.mem_nhds hz,su.continuousAt.tendsto.eventually prim,
    su.continuousAt.tendsto.eventually (sa.eventually (by decide)),su.continuousAt.tendsto.eventually (sb.eventually (by decide)),
    (su.of_le (show (1:WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide),
    su.continuousAt.tendsto.eventually (sd.continuousAt.eventually_ne nz)] with y data hy P' a' b' u' live
  have du := u'.differentiableAt (by decide)
  have rd := P'.hasFDerivAt.comp y du.hasFDerivAt
  refine ⟨rd.differentiableAt,fun i => ?_⟩
  have row := principal_weight_divergence du (a'.differentiableAt (by decide)) (b'.differentiableAt (by decide))
    (fun i j => (strain_entries_smooth c y hy i j).1.differentiableAt (by simp))
    (fun i j => (strain_entries_smooth c y hy i j).2.differentiableAt (by simp)) data.2.1
    (reciprocal_principal_reading live data.1 data.2.1)
  rw [row,data.2.2.1,data.2.2.2,rd.fderiv]
  simp [h,invariantGradient,pd]; ring

/-- For an arbitrary C³ energy defined near the actual invariant pair,
a regular physical germ supplies a local pressure in the original
constitutive stress convention. No extension of the energy law is used. -/
theorem arbitrary_energy_regular_pressure {c : Chart} {z : V} (hz : z ∈ c.target)
    {j : Fin 2} (profile : physicalForceProfileGerm c j z)
    (vol : ∀ᶠ y in 𝓝 z, (spatialB c y).det = 1) (W : Pair → ℝ)
    (sw : ContDiffAt ℝ 3 W (tracePair (spatialB c z))) :
    ∃ p : V → ℝ, p z = 0 ∧ pressureBalances (elastic c W) p z := by
  let u := fun y => tracePair (spatialB c y) j
  obtain ⟨_,H,D,f,g,sh,sd,sf,sg,pos,law⟩ := profile
  let J := fun t i => H i t
  have pair : ∀ᶠ y in 𝓝 z, tracePair (spatialB c y) = J (u y) := law.mono fun _ h => funext h.1
  have su : ContDiffAt ℝ ∞ u z := (contDiffAt_pi.mp (tracePair_smooth c z hz)) j
  have sj : ContDiffAt ℝ ∞ J (u z) := contDiffAt_pi.mpr sh
  let a := fun (i : Fin 2) t => 2*fderiv ℝ W (J t) (basisVector i)
  have smooth (i : Fin 2) : ContDiffAt ℝ 2 (a i) (u z) := by
    have w : ContDiffAt ℝ 3 W (J (u z)) := pair.self_of_nhds ▸ sw
    exact contDiffAt_const.mul (((w.fderiv_right (m := 2) (by decide)).clm_apply (contDiffAt_const (c := basisVector i))).comp _ (sj.of_le (by decide)))
  obtain ⟨p,base,work⟩ := weighted_profile_pressure hz su sd sf sg (smooth 0) (smooth 1).neg pos.ne'
    (vol.and (law.mono fun _ h => h.2))
  refine ⟨p,base,pressure_of_stress_germ ?_ work⟩
  filter_upwards [pair] with y eq
  simp only [elastic,eq,a,neg_smul,sub_eq_add_neg]

end
end Ericksen.Variable
