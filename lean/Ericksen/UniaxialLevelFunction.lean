import Ericksen.UniaxialFrameExclusion
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.Dilation Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- A C³ uniaxial flat development at a single mark and the actual scalar
projector pressure force zero director helicity throughout a neighborhood. -/
theorem uniaxial_zero_helicity {n F : V → V} {p : V → ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n z) (sf : ContDiffAt ℝ 3 F z)
    (data : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p z) :
    ∀ᶠ y in 𝓝 z,directorHelicity n y=0 := by
  obtain ⟨e,eq,se,gr⟩:=director_frame_germ sn (data.mono fun _ h=>h.1)
  have hq : t^2≠1 := by intro h;apply distinct;nlinarith [sq_nonneg (t-1),mul_self_pos.mpr (sub_ne_zero.mpr distinct)]
  have met:=data.mono fun _ h=>h.2
  rw [←eq] at met bal ⊢
  have ex:=uniaxial_frame_exclusion (sq_pos_of_pos pos) hq se sf gr met bal
  have ss : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ 3 (e i) y:=Filter.eventually_all.mpr fun i=>(se i).eventually (by decide)
  filter_upwards [gr.eventually_nhds,ss,ex] with y g s h
  exact (normal_bracket_zero_iff_helicity g (fun i=>(s i).differentiableAt (by decide))).mp h.1

/-- The actual balancing pressure supplies a local regular level function.
Its derivative is exp(p) times the metric dual of the simple director, so its
level planes and the repeated eigenspaces coincide point by point. -/
theorem uniaxial_leaf_label {n F : V → V} {p : V → ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n z) (sf : ContDiffAt ℝ 3 F z)
    (data : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p z) :
    ∃ u : V → ℝ, ∀ᶠ y in 𝓝 z,ContDiffAt ℝ 2 u y ∧
      HasFDerivAt u (pressureLeafForm n p y) y ∧ fderiv ℝ u y (n y)=Real.exp (p y) ∧
      ∀ v : V,fderiv ℝ u y v=0 ↔ dot (n y) v=0 := by
  have van:=uniaxial_zero_helicity pos distinct sn sf data bal
  have unit:=data.mono fun _ h=>h.1
  have form : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ 1 (pressureLeafForm n p) y ∧
      ∀ v w : V,fderiv ℝ (pressureLeafForm n p) y v w=fderiv ℝ (pressureLeafForm n p) y w v := by
    filter_upwards [sn.eventually (by decide),unit.eventually_nhds,eventually_eventually_nhds.mpr bal,van] with y s un b vh
    have sp:=director_pressure_regular (s.of_le (by decide)) b
    constructor
    · change ContDiffAt ℝ 1 (fun y=>∑ i : Fin 3,(Real.exp (p y) • n y) i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) y
      apply ContDiffAt.sum;intro i _
      exact (contDiffAt_pi.mp ((sp.of_le (by decide)).exp.smul (s.of_le (by decide))) i).smul contDiffAt_const
    · intro v w
      apply sub_eq_zero.mp
      simpa only [vh,mul_zero,zero_mul] using pressure_leaf_exterior (s.differentiableAt (by decide)) un b v w
  obtain ⟨u,du⟩:=pressure_of_closed_form _ z form
  refine ⟨u,?_⟩
  filter_upwards [du.eventually_nhds,form,unit] with y d f h
  have smooth : ContDiffAt ℝ 2 u y := contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨_,⟨_,d,fun _ k=>k⟩,f.1⟩
  have eval (v : V) : fderiv ℝ u y v=Real.exp (p y)*dot (n y) v := by
    rw [d.self_of_nhds.fderiv,pressureLeafForm,axisForm_apply];exact smul_dotProduct ..
  exact ⟨smooth,d.self_of_nhds,by rw [eval,h,mul_one],fun v=>by rw [eval];simp [Real.exp_ne_zero]⟩

/-- Involutivity for arbitrary differentiable tangent fields, from a regular
level function. Tangency is required on a germ, not only at the marked point. -/
theorem bracket_tangent_to_label {u : V → ℝ} {n X Y : V → V} {z : V}
    (su : ContDiffAt ℝ 2 u z) (dx : DifferentiableAt ℝ X z) (dy : DifferentiableAt ℝ Y z)
    (kernel : ∀ᶠ y in 𝓝 z,∀ v : V,fderiv ℝ u y v=0 ↔ dot (n y) v=0)
    (tangent : ∀ᶠ y in 𝓝 z,dot (n y) (X y)=0 ∧ dot (n y) (Y y)=0) :
    dot (n z) (bracket X Y z)=0 := by
  have zeroX : along X u =ᶠ[𝓝 z] fun _=>0 := (kernel.and tangent).mono fun y h=>(h.1 _).mpr h.2.1
  have zeroY : along Y u =ᶠ[𝓝 z] fun _=>0 := (kernel.and tangent).mono fun y h=>(h.1 _).mpr h.2.2
  apply (kernel.self_of_nhds _).mp
  have c:=commutes_on_scalar X Y u z su dx dy
  simpa [Tilt.along_eq zeroX,Tilt.along_eq zeroY,along,zeroX.fderiv_eq,zeroY.fderiv_eq] using c.symm

/-- The archived Appendix C Frobenius conclusion, already at finite order
C³ at the mark for the director and the Euclidean development. -/
theorem double_plane_frobenius {n F : V → V} {p : V → ℝ} {z : V} {t : ℝ}
    (pos : 0<t) (distinct : t≠1) (sn : ContDiffAt ℝ 3 n z) (sf : ContDiffAt ℝ 3 F z)
    (data : ∀ᶠ y in 𝓝 z,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p z)
    {X Y : V → V} (dx : DifferentiableAt ℝ X z) (dy : DifferentiableAt ℝ Y z)
    (tangent : ∀ᶠ y in 𝓝 z,dot (n y) (X y)=0 ∧ dot (n y) (Y y)=0) :
    dot (n z) (fderiv ℝ Y z (X z)-fderiv ℝ X z (Y z))=0 := by
  obtain ⟨u,h⟩:=uniaxial_leaf_label pos distinct sn sf data bal
  exact bracket_tangent_to_label h.self_of_nhds.1 dx dy (h.mono fun _ k=>k.2.2.2) tangent
end
end Ericksen.Repeated
