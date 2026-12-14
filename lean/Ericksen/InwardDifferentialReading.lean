import Ericksen.InwardBidirectionalSeries

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y Z : ℝ×ℝ → E} {u v w : ℕ → ℕ → E}

/-- An ordinary derivative in the outer coordinate shifts precisely that mixed index. -/
theorem inward_slice_derivative [CompleteSpace E] (h : InwardSlices X u) (g : InwardSlices Y v)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),Y q=deriv (fun t => X (t,q.2)) q.1) (n k : ℕ) :
    v n k=((n+1:ℕ):ℝ) • u (n+1) k := by
  have rows : inwardScaledRow v n =ᶠ[𝓝 0] fun s => ((n+1:ℕ):ℝ) • inwardScaledRow u (n+1) s := by
    filter_upwards [h.outer,g.outer,inward_slice_eventually eq] with s hx hy he
    exact congrFun (inward_power_unique hy (inward_power_derivative hx) he) n
  exact congrFun (inward_power_unique (g.inner n) (inward_power_smul (h.inner (n+1)) _) rows) k

/-- The Euler derivative in the outer coordinate acts diagonally on the mixed coefficients. -/
theorem inward_slice_euler [CompleteSpace E] (h : InwardSlices X u) (g : InwardSlices Y v)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),Y q=q.1 • deriv (fun t => X (t,q.2)) q.1) (n k : ℕ) :
    v n k=(n:ℝ) • u n k := by
  have rows : inwardScaledRow v n =ᶠ[𝓝 0] fun s => (n:ℝ) • inwardScaledRow u n s := by
    filter_upwards [h.outer,g.outer,inward_slice_eventually eq] with s hx hy he
    exact congrFun (inward_power_unique hy (inward_power_euler hx) he) n
  exact congrFun (inward_power_unique (g.inner n) (inward_power_smul (h.inner n) _) rows) k

/-- An identity of three joint germs gives the corresponding difference at each bidegree. -/
theorem inward_slice_difference (h : InwardSlices X u) (g : InwardSlices Y v) (l : InwardSlices Z w)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),X q=Y q-Z q) (n k : ℕ) : u n k=v n k-w n k := by
  have rows : inwardScaledRow u n =ᶠ[𝓝 0] fun s => inwardScaledRow v n s-inwardScaledRow w n s := by
    filter_upwards [h.outer,g.outer,l.outer,inward_slice_eventually eq] with s hx hy hz he
    exact congrFun (inward_power_unique hx (inward_power_sub hy hz) he) n
  exact congrFun (inward_power_unique (h.inner n) (inward_power_sub (g.inner n) (l.inner n)) rows) k

/-- The two analytic field identities give the Euler weight n−k and the axial
derivative multiplier k+1 for the actual coefficients of their right-hand sides. -/
theorem inward_differential_weights [CompleteSpace E]
    {p qR qZ : FormalMultilinearSeries ℝ (ℝ×ℝ) E}
    (hp : HasFPowerSeriesAt X p 0) (hr : HasFPowerSeriesAt Y qR 0) (hz : HasFPowerSeriesAt Z qZ 0)
    (eq : ∀ᶠ q in 𝓝 (0:ℝ×ℝ),fderiv ℝ X q (q.1,-q.2)=Y q ∧ fderiv ℝ X q (0,1)=Z q) :
    ∀ n k, inwardCoefficient qR n k=((n:ℝ)-(k:ℝ)) • inwardCoefficient p n k ∧
      inwardCoefficient qZ n k=((k+1:ℕ):ℝ) • inwardCoefficient p n (k+1) := by
  let A := fun q : ℝ×ℝ => q.1 • fderiv ℝ X q (1,0)
  let B := fun q : ℝ×ℝ => q.2 • fderiv ℝ X q (0,1)
  have an := hp.analyticAt.fderiv
  obtain ⟨a,ha⟩ : AnalyticAt ℝ A 0 := analyticAt_fst.smul (((ContinuousLinearMap.apply ℝ E ((1,0):ℝ×ℝ)).analyticAt _).comp an)
  obtain ⟨b,hb⟩ : AnalyticAt ℝ B 0 := analyticAt_snd.smul (((ContinuousLinearMap.apply ℝ E ((0,1):ℝ×ℝ)).analyticAt _).comp an)
  obtain ⟨sx,tx⟩ := inward_bidirectional_slices hp
  obtain ⟨sa,_⟩ := inward_bidirectional_slices ha
  obtain ⟨sb,tb⟩ := inward_bidirectional_slices hb
  have dx : ∀ᶠ q : ℝ×ℝ in 𝓝 0,deriv (fun t => X (t,q.2)) q.1=fderiv ℝ X q (1,0) ∧
      deriv (fun t => X (q.1,t)) q.2=fderiv ℝ X q (0,1) := by
    filter_upwards [hp.analyticAt.eventually_analyticAt] with q h
    have d := h.differentiableAt.hasFDerivAt
    exact ⟨(d.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv,
      (d.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv⟩
  have sw : Tendsto (Prod.swap : ℝ×ℝ → ℝ×ℝ) (𝓝 0) (𝓝 0) := continuous_swap.continuousAt
  intro n k
  have ar := inward_slice_euler sx sa (dx.mono fun q h => by simp only [A,h.1]) n k
  have br := inward_slice_euler tx tb ((sw.eventually dx).mono fun q h => congrArg (fun v : E => q.1 • v) h.2.symm) k n
  have z := inward_slice_derivative tx (inward_bidirectional_slices hz).2
    ((sw.eventually (eq.and dx)).mono fun q h => h.1.2.symm.trans h.2.2.symm) k n
  refine ⟨?_,z⟩
  rw [inward_slice_difference (inward_bidirectional_slices hr).1 sa sb _ n k,ar,br,sub_smul]
  filter_upwards [eq] with q h
  rw [←h.1]
  change _ = q.1 • (fderiv ℝ X q) (1,0)-q.2 • (fderiv ℝ X q) (0,1)
  rw [←map_smul,←map_smul,←map_sub]
  congr 1
  ext <;> simp

end
end Ericksen.Plane.CylinderModes
