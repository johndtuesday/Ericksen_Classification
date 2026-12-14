import Ericksen.Axis
import Ericksen.Statement
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Ericksen
open Local Set Filter Topology
noncomputable section

/-- Horizontal unit material or current direction in Cartesian coordinates. -/
def axisRay (t : ℝ) : V := ![Real.cos t, Real.sin t, 0]

private lemma axisRay_add (t s : ℝ) :
    axisRay (t+s) = Real.cos s • axisRay t + Real.sin s • axisRay (t+Real.pi/2) := by
  ext i
  fin_cases i <;> simp [axisRay, Real.cos_add, Real.sin_add] <;> ring

private def along (t : ℝ) : V →ₗ[ℝ] ℝ where
  toFun v := Real.cos t * v 0 + Real.sin t * v 1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

private lemma along_ray (t s : ℝ) : along t (axisRay (t+s)) = Real.cos s := by
  change Real.cos t * Real.cos (t+s) + Real.sin t * Real.sin (t+s) = _
  conv_rhs => rw [← add_sub_cancel_left t s, Real.cos_sub]
  ring

/-- Agreement for strictly positive radii determines the actual Cartesian
derivative on a ray. Continuity at the axis also determines the center value. -/
theorem axisDerivativeOnRay (f : V → V) (L : V →L[ℝ] V) (p q v w : V)
    (hf : HasFDerivAt f L p)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, f (p + r • v) = q + r • w) : L v = w := by
  have ray (p v : V) : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hd : HasDerivAt (fun r : ℝ => f (p + r • v)) (L v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt _ _ (ray p v)
    simpa using hf
  have hc := tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((ray q w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ => Eq.symm))
  have hw := (ray q w).hasDerivWithinAt.congr_of_eventuallyEq h hc
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hw.derivWithin (uniqueDiffWithinAt_Ioi 0))

/-- At fixed axial height after a=0, the F3 transverse slope is scale=√A.
Both central azimuths are arbitrary. Sector and radial agreements are germs. -/
theorem f3AxisRayIdentity (f : V → V) (L : V →L[ℝ] V) (p q : V)
    (sourceAngle targetAngle scale k : ℝ) (hs : 0 < scale) (hf : HasFDerivAt f L p)
    (sector : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      f (p + r • axisRay (sourceAngle+t)) =
        q + r • (scale • axisRay (targetAngle+k*t))) :
    ∃ a b : ℝ, (fun t => a * Real.cos t + b * Real.sin t) =ᶠ[𝓝 0]
      (fun t => Real.cos (k*t)) := by
  let A := (along targetAngle).comp L.toLinearMap
  refine ⟨A (axisRay sourceAngle) / scale, A (axisRay (sourceAngle+Real.pi/2)) / scale, ?_⟩
  filter_upwards [sector] with t ht
  have h := congrArg (along targetAngle) (axisDerivativeOnRay f L p q _ _ hf ht)
  change A (axisRay (sourceAngle+t)) = along targetAngle (scale • _) at h
  rw [axisRay_add, map_add, map_smul, map_smul, map_smul, along_ray] at h
  simp only [smul_eq_mul] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hs.ne']
  linarith

theorem f3AxisFrequencyOfSector (f : V → V) (L : V →L[ℝ] V) (p q : V)
    (sourceAngle targetAngle scale k : ℝ) (hs : 0 < scale) (hf : HasFDerivAt f L p)
    (sector : ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      f (p + r • axisRay (sourceAngle+t)) =
        q + r • (scale • axisRay (targetAngle+k*t))) : k = 1 ∨ k = -1 := by
  obtain ⟨a,b,hab⟩ := f3AxisRayIdentity f L p q sourceAngle targetAngle scale k hs hf sector
  exact f3AxisFrequency a b k hab

/-- The literal Table 11 row at C=a=0 on one fixed-Z section. A Cartesian
Chart contains the axis itself, so differentiability there follows from its
smoothness. No hypothesis about a derivative bound on the sector is used. -/
theorem f3AxisFrequencyOfChart (c : Chart) (A k δ b z θ : ℝ) (hA : 0 < A)
    (volume : A * (k*b-δ*0) = 1) (axis : (![0,0,z] : V) ∈ c.source)
    (agree : let row := Family.cylinderCylinder A 0 k δ 0 b volume
      ∀ᶠ t : ℝ in 𝓝 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (c.place ⟨row.source ![r,θ+t,z]⟩).coords = row.current ![r,θ+t,z]) :
    k = 1 ∨ k = -1 := by
  let f := fun x : V => (c.place ⟨x⟩).coords
  have hf : DifferentiableAt ℝ f (![0,0,z] : V) :=
    ((c.smooth _ axis).contDiffAt (c.openSource.mem_nhds axis)).differentiableAt (by simp)
  apply f3AxisFrequencyOfSector f _ (![0,0,z] : V) (![0,0,b*z] : V)
    θ (k*θ+δ*z) (Real.sqrt A) k (Real.sqrt_pos.mpr hA) hf.hasFDerivAt
  filter_upwards [agree] with t ht
  filter_upwards [ht, self_mem_nhdsWithin] with r hr hpos
  have pos : 0 < r := hpos
  have src : (![0,0,z] : V) + r • axisRay (θ+t) = cyl r (θ+t) z := by
    ext i
    fin_cases i <;> simp [axisRay,cyl]
  rw [src]
  change (c.place ⟨cyl r (θ+t) z⟩).coords = _
  rw [show (c.place ⟨cyl r (θ+t) z⟩).coords =
    cyl (Real.sqrt (A*r^2+0)) (k*(θ+t)+δ*z) (0*(θ+t)+b*z) from hr]
  rw [add_zero, Real.sqrt_mul hA.le, Real.sqrt_sq pos.le]
  rw [show k*(θ+t)+δ*z = (k*θ+δ*z)+k*t by ring]
  ext i
  fin_cases i <;> simp [cyl,axisRay] <;> ring

end
end Ericksen
