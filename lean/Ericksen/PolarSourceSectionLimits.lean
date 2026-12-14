import Ericksen.PolarSourceSection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- In a pole-distance sequence with scales tending to zero and signed
height tending to H ≠ 0, the Euclidean source metric, signed density and
squared speed converge at every point of the whole angular cover. -/
theorem pole_source_metric_limits (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0)
    (δ h : ℕ→ℝ) {H : ℝ} (nz : H≠0) (scale : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 H))
    (B : Set P) :
    PoleMetricReadings B (fun n=>poleSourceSection (δ n) (h n)) (polarRulerGenerator Y U) ![1,0,1] H (H^2) := by
  have facts (x : P) := fun n=>pole_source_readings Y U ort det ω spin cen (δ n) (h n) x
  let s:=fun n x=>properOrbitReading (polarRulerGenerator Y U) (poleSourceSection (δ n) (h n)) x
  have W (x : P) : Tendsto (fun n=>(s n x).speed x) atTop (𝓝 (H^2)):=by
    simp_rw [show ∀ n,(s n x).speed x=_ from fun n=>(facts x n).1]
    simpa using (height.pow 2).add ((((scale.mul_const (Real.exp (x 0))).pow 2).mul_const (1+ω^2)))
  refine ⟨fun x _=>W x,?_,?_⟩
  · intro x _
    change Tendsto (fun n=>(s n x).density x) atTop _
    simp_rw [show ∀ n,(s n x).density x=_ from fun n=>(facts x n).2.1]
    simpa only [two_mul,Real.exp_add,←sq,mul_comm H] using height.mul_const ((Real.exp (x 0))^2)
  · intro x _
    let r:=Real.exp (x 0)
    have m (i : Fin 2) : Tendsto (fun n=>(s n x).mixed i x) atTop (𝓝 0):=by
      fin_cases i
      · change Tendsto (fun n=>(s n x).mixed 0 x) atTop _
        simp_rw [show ∀ n,(s n x).mixed 0 x=_ from fun n=>(facts x n).2.2.1]
        simpa using scale.mul_const (r^2)
      · change Tendsto (fun n=>(s n x).mixed 1 x) atTop _
        simp_rw [show ∀ n,(s n x).mixed 1 x=_ from fun n=>(facts x n).2.2.2.1]
        simpa using (scale.mul_const ω).mul_const (r^2)
    have corr (i j : Fin 2) : Tendsto (fun n=>(s n x).mixed i x*(s n x).mixed j x/(s n x).speed x) atTop (𝓝 0):=by
      simpa using ((m i).mul (m j)).div (W x) (pow_ne_zero 2 nz)
    have entry (i j : Fin 2) (K : ℝ) (eq : ∀ n,dot ((s n x).tangent i x) ((s n x).tangent j x)=K) :
        Tendsto (fun n=>(s n x).gramEntry i j x) atTop (𝓝 K):=by
      simp_rw [OrbitSection.gramEntry,eq]
      simpa using (corr i j).const_sub K
    have er : Real.exp (2*x 0)=r^2:=by rw [two_mul,Real.exp_add,pow_two]
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · simpa [er,s,r] using entry 0 0 (r^2) (fun n=>(facts x n).2.2.2.2.1)
    · simpa [er,s,r] using entry 0 1 0 (fun n=>(facts x n).2.2.2.2.2.1)
    · simpa [er,s,r] using entry 1 1 (r^2) (fun n=>(facts x n).2.2.2.2.2.2)

/-- Uniform physical source section bounds on any coordinate ball in a
slab with positive absolute axial height. The lower bound for the signed
volume depends on its innermost log radius. -/
theorem pole_source_section_bounds (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0)
    (δ h : ℕ→ℝ) {m M D : ℝ} (pm : 0<m) (cap : ∀ n,m≤|h n| ∧ |h n|≤M ∧ |δ n|≤D)
    (p : P) (R : ℝ) :
    PoleSectionBounds (ball p R) (fun n=>poleSourceSection (δ n) (h n)) (polarRulerGenerator Y U) := by
  have facts (n) (x : P):=pole_source_readings Y U ort det ω spin cen (δ n) (h n) x
  refine ⟨pole_source_position_jets δ h p R,⟨|M|,abs_nonneg _,?_⟩,⟨|D|,abs_nonneg _,?_⟩,
    ⟨m^2,sq_pos_of_pos pm,?_⟩,⟨m*(Real.exp (p 0-R))^2,by positivity,?_⟩⟩
  · intro n
    rw [pole_posed_velocity Y U ort det ω spin cen]
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i;fin_cases i <;> simp [poleSourceSection,Real.norm_eq_abs]
    exact (cap n).2.1.trans (le_abs_self _)
  · intro n;exact (cap n).2.2.trans (le_abs_self _)
  · intro n x _;dsimp only;rw [(facts n x).1,abs_of_nonneg (by positivity)]
    have b:=(sq_le_sq₀ pm.le (abs_nonneg _)).mpr (cap n).1
    rw [sq_abs] at b
    exact b.trans (le_add_of_nonneg_right (by positivity))
  · intro n x hx
    dsimp only
    rw [(facts n x).2.1,abs_mul,abs_of_nonneg (sq_nonneg (Real.exp (x 0)))]
    have d : |x 0-p 0|≤‖x-p‖:=by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-p) 0
    rw [mem_ball,dist_eq_norm] at hx
    have lo : p 0-R≤x 0:=by linarith [(abs_le.mp (d.trans hx.le)).1]
    exact mul_le_mul (cap n).1 (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr lo) 2) (sq_nonneg _) (abs_nonneg _)

end
end Ericksen.Plane.Dilation
