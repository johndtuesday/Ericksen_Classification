import Ericksen.PolarMeasuredObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open private Ericksen.Phase.planar_deriv from Ericksen.RulerTangent

/-- Pull a Cartesian planar covector back along the actual log-polar coordinate
map. The two entries pair with its radial and angular coordinate derivatives. -/
def poleLogCovector (x q : P) : P :=
  fun i=>dotProduct q (dir (basisVector i) (planar 1 0) x)

/-- The squared Euclidean length of the log-coordinate covector is exactly
the physical squared length times the squared physical radius. -/
theorem pole_log_covector_square (x q : P) :
    (poleLogCovector x q 0)^2+(poleLogCovector x q 1)^2=
      (Real.exp (x 0))^2*((q 0)^2+(q 1)^2) := by
  simp [poleLogCovector,(Ericksen.Phase.planar_deriv 1 0 x).2,planarColumn,basisVector,dotProduct,Fin.sum_univ_two]
  linear_combination (Real.exp (x 0))^2*((q 0)^2+(q 1)^2)*Real.sin_sq_add_cos_sq (x 1)

/-- A physical Euclidean bound gives the required exponential ray bound in
Lean's product norm on log-coordinate covectors. -/
theorem pole_log_covector_upper (x q : P) {C : ℝ} (pos : 0≤C) (bound : (q 0)^2+(q 1)^2≤C^2) :
    ‖poleLogCovector x q‖≤C*Real.exp (x 0) := by
  have sq:=pole_log_covector_square x q
  have cap:=mul_le_mul_of_nonneg_left bound (sq_nonneg (Real.exp (x 0)))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg pos (Real.exp_pos _).le)).mpr
  intro i;rw [Real.norm_eq_abs]
  have hi : (poleLogCovector x q i)^2≤(C*Real.exp (x 0))^2:=by
    rw [mul_pow,mul_comm (C^2)]
    apply le_trans _ (sq.le.trans cap)
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have nn:=mul_nonneg pos (Real.exp_pos (x 0)).le
  exact (sq_le_sq₀ (abs_nonneg _) nn).mp (by simpa only [sq_abs] using hi)

/-- At radius one a physically unit Euclidean covector stays uniformly away
from zero in the product norm, at every real lifted longitude. -/
theorem pole_log_covector_mark (t : ℝ) (q : P) (unit : (q 0)^2+(q 1)^2=1) :
    1/2≤‖poleLogCovector ![0,t] q‖ := by
  let h:=poleLogCovector ![0,t] q
  have sq : (h 0)^2+(h 1)^2=1:=by simpa [h,unit] using pole_log_covector_square (![0,t]:P) q
  have a:=sq_le_sq₀ (norm_nonneg (h 0)) (norm_nonneg h) |>.mpr (norm_le_pi_norm h 0)
  have b:=sq_le_sq₀ (norm_nonneg (h 1)) (norm_nonneg h) |>.mpr (norm_le_pi_norm h 1)
  simp only [Real.norm_eq_abs,sq_abs] at a b
  change 1/2≤‖h‖
  nlinarith [norm_nonneg h]

/-- The marked obstruction stated in the physical Cartesian norm. The raw
normalized connections agree eventually at each interior label and at the
moving marks with pullbacks of the supplied normalized physical covectors. -/
theorem polar_cartesian_obstruction {b : ℝ} (pb : 0<b) (N : Matrix (Fin 2) (Fin 2) ℝ) (sym : N.transpose=N)
    (eig : ∃ s t : ℝ,0<s ∧ s<t ∧ ∀ z : ℝ,(N-z • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ z=s ∨ z=t)
    (α β : ℝ) (nα : α≠0) (nβ : β≠0) (raw : ℕ→P→P) (ε A : ℕ→ℝ)
    (pa : ∀ n,0<A n) (pe : ∀ n,0<ε n) (small : Tendsto (fun n=>ε n/A n) atTop (𝓝 0))
    (cover : PolarMeasuredCover (poleLogDisk b) raw ε A (α • (![1,0,1]:Sym)) (β • (![N 1 1,-N 0 1,N 0 0]:Sym)))
    (q : ℕ→P→P) (read : ∀ x∈poleLogDisk b,∀ᶠ n in atTop,(A n)⁻¹ • raw n x=poleLogCovector x (q n x))
    (bound : ∀ t : ℝ,∃ C : ℝ,0≤C ∧ ∀ l : ℝ,l<b → ∀ᶠ n in atTop,let w:=q n ![l,t];(w 0)^2+(w 1)^2≤C^2)
    (θ : ℕ→ℝ) {t : ℝ} (move : Tendsto θ atTop (𝓝 t))
    (marked : ∀ᶠ n in atTop,let x : P:=![0,θ n];let w:=q n x
      (A n)⁻¹ • raw n x=poleLogCovector x w ∧ (w 0)^2+(w 1)^2=1) : False := by
  let mark:=fun n=>(![0,θ n]:P)
  have mv : Tendsto mark atTop (𝓝 (![0,t]:P)):=tendsto_pi_nhds.mpr (fun i=>by fin_cases i;exact tendsto_const_nhds;exact move)
  apply polar_measured_obstruction b N sym eig α β nα nβ raw ε A pa pe small cover _ _ (show (![0,t]:P)∈poleLogDisk b from pb) mark mv
  · refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [marked] with n h
    rw [show (A n)⁻¹ • raw n (mark n)=_ from h.1];exact pole_log_covector_mark _ _ h.2
  · intro t;obtain ⟨C,pc,hC⟩:=bound t
    refine ⟨C,?_⟩;intro l hl
    filter_upwards [read (![l,t]:P) hl,hC l hl] with n eq h
    rw [eq];exact pole_log_covector_upper _ _ pc h

end
end Ericksen.Plane.Dilation
