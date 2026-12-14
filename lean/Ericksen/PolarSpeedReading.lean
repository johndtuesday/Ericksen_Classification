import Ericksen.PrincipalVelocityEstimates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- The ratio of squared spatial to material velocity along the developed shell. -/
def shellSpeedRatio (c : MaterialCircleBand) (U : Mat) (r : ℝ) (G : shellStrip→V) (z : shellStrip) : ℝ :=
  properSpeedSq c.spatial (G z)/properSpeedSq c.material (materialShellMark c.sourceCenter U r z)

/-- Euclidean size and squared speed are continuous Cartesian readings. -/
theorem continuous_velocity_readings {k : ℝ} (Y : Generator k) :
    Continuous (fun x=>readingLength (Y.field x)) ∧ Continuous (fun x=>dotProduct (Y.field x) (Y.field x)) := by
  have field : Continuous Y.field := ((continuous_const.smul continuous_id).add Y.rotation.continuous).add continuous_const
  have ct : Continuous (fun x=>dotProduct (Y.field x) (Y.field x)):=continuous_finset_sum _ (fun i _=>((continuous_apply i).comp field).mul ((continuous_apply i).comp field))
  exact ⟨Real.continuous_sqrt.comp ct,ct⟩

/-- The source marks have the exact Euclidean radius, independently of lifted longitude. -/
theorem shell_centered_length (q : V) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (pr : 0≤r) (z : shellStrip) :
    readingLength (materialShellMark q U r z-q)=r := by
  let E:=U.mulVec (polarDirections z.val.1 z.val.2 0)
  have one : dotProduct E E=1:=by simpa [E] using sphere_row_dot (polar_directions_orthogonal U ort z.val.1 z.val.2) 0 0
  have eq : materialShellMark q U r z-q=r • E:=by simp [materialShellMark,shellPoint,E]
  rw [eq];change Real.sqrt _=r
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,one,mul_one,←pow_two,Real.sqrt_sq pr]

/-- Both speed bounds hold on the full physical sphere, uniformly for every lifted label. -/
theorem shell_speed_bounds (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (pr : 0<r) :
    ∃ B>0,∀ z : shellStrip,r≤readingLength (c.material.field (materialShellMark c.sourceCenter U r z)) ∧
      readingLength (c.material.field (materialShellMark c.sourceCenter U r z))≤B := by
  obtain ⟨B,bound⟩:=(isCompact_closedBall c.sourceCenter r).exists_bound_of_continuousOn (continuous_velocity_readings c.material).1.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun z=>⟨shell_velocity_length_floor c U ort pr z,?_⟩⟩
  have hz : materialShellMark c.sourceCenter U r z∈closedBall c.sourceCenter r:=by
    rw [mem_closedBall,dist_eq_norm]
    exact (sup_norm_le_readingLength _).trans_eq (shell_centered_length _ _ ort pr.le z)
  exact (le_abs_self _).trans ((bound _ hz).trans (le_max_right ..))

/-- A physical representative of the same ambient germ gives exactly the
same placed point and the same derivative action on the material velocity. -/
theorem polar_rep_velocity {d : V} (c : MaterialCircleBand) (U : Mat) (r : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r)
    (z : shellStrip) (f : BasedFrame d) (mark : f.chart.base.coords=materialShellMark c.sourceCenter U r z)
    (rep : S z∈graph (placed f.chart) univ) :
    f.point=G z ∧ fderiv ℝ (placed f.chart) f.chart.base.coords (c.material.field f.chart.base.coords)=c.spatial.field (G z) := by
  obtain ⟨g,m,img,_,law,gr⟩:=polar_section_representative c U r S G phys read z
  have eq:=Germ.coe_eq.mp (rep.2.symm.trans gr.2)
  rw [(phys z).1,←mark] at eq
  have val : f.point=G z:=(congrArg (placed f.chart) mark).trans (read z _ rep).self_of_nhds.symm
  refine ⟨val,?_⟩
  change placed f.chart =ᶠ[𝓝 f.chart.base.coords] placed g.chart at eq
  rw [eq.fderiv_eq,←img]
  rw [←m] at mark
  rw [mark];exact law.self_of_nhds

/-- The placement and the ratio of the two physical squared speeds are
continuous on the whole unwrapped strip, without a global signed frame. -/
theorem shell_speed_ratio_continuous {d : V} (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1)
    {r : ℝ} (pr : 0<r) (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r) :
    Continuous G ∧ Continuous (shellSpeedRatio c U r G) := by
  have ct : Continuous G:=by
    apply continuous_iff_continuousAt.mpr;intro z
    obtain ⟨f,m,_,_,_,rep⟩:=polar_section_representative c U r S G phys read z
    have cF : ContinuousAt (placed f.chart) f.chart.base.coords:=f.chart.smooth.continuousOn.continuousAt (f.chart.openSource.mem_nhds f.chart.hasBase)
    rw [m] at cF
    exact (cF.comp (material_shell_mark_continuous _ _ _).continuousAt).congr (read z _ rep).symm
  refine ⟨ct,((continuous_velocity_readings c.spatial).2.comp ct).div
    ((continuous_velocity_readings c.material).2.comp (material_shell_mark_continuous _ _ _)) (fun z=>?_)⟩
  change dotProduct _ _≠0
  rw [←readingLength_sq]
  exact pow_ne_zero _ (pr.trans_le (shell_velocity_length_floor c U ort pr z)).ne'

/-- Every representative reads the same spectral estimate using physical
squared speeds and the actual right Cauchy–Green tensor. -/
theorem shell_rep_principal_errors {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1) {r : ℝ} (pr : 0<r)
    (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip→V)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U r z ∧ materialRealizedGerm d c (S z))
    (read : ∀ z (F : V→V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark c.sourceCenter U r)
    (z : shellStrip) (f : BasedFrame d) (mark : f.chart.base.coords=materialShellMark c.sourceCenter U r z)
    (rep : S z∈graph (placed f.chart) univ) (i : Fin 3) :
    let v:=c.material.field f.chart.base.coords
    let C:=pullMetric (placed f.chart) f.chart.base.coords
    readingLength (C.mulVec v-d i • v)≤stretchDifferenceBound d*readingLength v*directorSine f v i ∧
      |shellSpeedRatio c U r G z-d i|≤stretchDifferenceBound d*directorSine f v i^2 := by
  intro v C
  have pv : 0<readingLength v:=by dsimp only [v];rw [mark];exact pr.trans_le (shell_velocity_length_floor c U ort pr z)
  obtain ⟨lin,quad⟩:=physical_principal_errors f pos inj v pv i
  have pair:=(polar_rep_velocity c U r S G phys read z f mark rep).2
  refine ⟨lin,?_⟩
  change |dotProduct (c.spatial.field (G z)) (c.spatial.field (G z))/dotProduct _ _-d i|≤_
  rw [←mark,←pair];exact quad

end
end Ericksen.Plane.Dilation
