import Ericksen.AxialKernelCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Matrix Local Phase Frame Cartesian Compatibility

theorem analytic_spin_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {a b : E → V} (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun z => crossProduct (a z) (b z)) x := by
  have A (i : Fin 3) := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp ha
  have B (i : Fin 3) := ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp hb
  apply analyticAt_pi_iff.mpr
  intro i; fin_cases i
  · exact ((A 1).mul (B 2)).sub ((A 2).mul (B 1))
  · exact ((A 2).mul (B 0)).sub ((A 0).mul (B 2))
  · exact ((A 0).mul (B 1)).sub ((A 1).mul (B 0))

/-- The recovered inverse differential is jointly analytic in ruler data and direction. -/
theorem analytic_inverse_ruler_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : V) {x : E} {X : E → RulerData} {v : E → V} (hx : AnalyticAt ℝ X x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun z => inverseDifferential d (X z) (v z)) x := by
  have form : (fun z => inverseDifferential d (X z) (v z))=
      fun z => ∑ i,v z i • inverseDifferential d (X z) (basisVector i) := by
    funext z
    conv_lhs => rw [←Cartesian.basis_sum (v z),map_sum]
    simp only [map_smul]
  rw [form]
  exact Finset.univ.analyticAt_sum fun i _ => (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp hv).smul
    ((inverseDifferential_analytic d _ _ trivial).comp hx)

set_option maxHeartbeats 800000 in
/-- Both angular vectors and both normalized translations may vary along the
sequence. Passing their four limits through the analytic ruler system
preserves a matching equation on an entire inverse-placement germ. -/
theorem varying_rotation_push_limit {d : V} {S : ℕ → V → RulerData} {T : V → RulerData}
    (finite : ∀ n,∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) (S n) x)
    (law : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) T x)
    (initial : Tendsto (fun n => S n 0) atTop (𝓝 (T 0)))
    {a b : ℕ → KillingData} {u v : KillingData}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (push : ∀ n,∀ᶠ x in 𝓝 (0:V),fderiv ℝ (inverseProjection ∘ S n) x ((b n).field x)=
      (a n).field (inverseProjection (S n x))) :
    ∀ᶠ x in 𝓝 (0:V),fderiv ℝ (inverseProjection ∘ T) x (v.field x)=u.field (inverseProjection (T x)) := by
  let P (q : (V × RulerData) × (KillingData × KillingData)) :=
    inverseDifferential d q.1.2 (q.2.2.field q.1.1) - q.2.1.field (inverseProjection q.1.2)
  have analytic : AnalyticOnNhd ℝ P univ := by
    intro q _
    have X : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.1.2) q :=
      analyticAt_snd.comp analyticAt_fst
    have A : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have B : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have coord : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.1.1) q := analyticAt_fst.comp analyticAt_fst
    have vv : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.2.2.field y.1.1) q :=
      (analytic_spin_action (analyticAt_fst.comp B) coord).add (analyticAt_snd.comp B)
    have uu : AnalyticAt ℝ (fun y : (V × RulerData) × (KillingData × KillingData) => y.2.1.field (inverseProjection y.1.2)) q :=
      (analytic_spin_action (analyticAt_fst.comp A) ((inverseProjection.analyticAt _).comp X)).add (analyticAt_snd.comp A)
    exact (analytic_inverse_ruler_action d X vv).sub uu
  have eq := ruler_identity_with_parameters initial (ha.prodMk_nhds hb) finite law P analytic (by
    intro n
    filter_upwards [finite n,push n] with x lx e
    rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw lx)).fderiv] at e
    exact sub_eq_zero.mpr e)
  filter_upwards [law,eq] with x lx e
  rw [(inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw lx)).fderiv]
  exact sub_eq_zero.mp e

/-- The closed fixed-spin level is compact in the Cartesian coordinate topology. -/
theorem compact_spin_level (G : ℝ) : IsCompact {w : V | dot w w=G} := by
  let box := Icc (fun _ : Fin 3 => -Real.sqrt G) (fun _ : Fin 3 => Real.sqrt G)
  have closed : IsClosed {w : V | dot w w=G} := isClosed_eq (by unfold dot; fun_prop) continuous_const
  apply isCompact_Icc.of_isClosed_subset closed
  change {w : V | dot w w=G} ⊆ box
  intro w h
  have sq (i : Fin 3) : (w i)^2≤G := by
    change dot w w=G at h
    rw [←h]; simpa [dot,dotProduct,pow_two] using
      (Finset.single_le_sum (f:=fun j : Fin 3 => w j*w j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  have bd (i : Fin 3) := abs_le.mp (show |w i|≤Real.sqrt G from Real.le_sqrt_of_sq_le (by simpa using sq i))
  exact ⟨fun i => (bd i).1,fun i => (bd i).2⟩

theorem killingData_spin (p : KillingData) : p.generator.spin=p.1 := by
  ext i; fin_cases i <;> simp [KillingData.generator,Generator.spin,crossProduct,basisVector]

end
end Ericksen.Plane.CylinderModes
