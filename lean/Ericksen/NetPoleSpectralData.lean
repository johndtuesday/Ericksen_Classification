import Ericksen.PhysicalNetPoleEquations
import Ericksen.HorizontalLapseHessian
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- A diagonal metric coefficient of the pencil on a pole leaf in coordinate
directions, at displacement ε from the pole. -/
def netPoleLength (L : Fin 3 → V → ℝ) (gap : V) (ε : ℝ) (j : Fin 3) (y : V) : ℝ :=
  (gap j+ε)⁻¹*Real.exp (2*L j y)

/-- The shape entry computed by differentiating the leaf metric in the normal
coordinate. The inverse-weight parameter cancels, for either sign. -/
theorem net_pole_shape_entry {L : Fin 3 → V → ℝ} {y : V} {gap : V} {ε : ℝ} (n j : Fin 3)
    (nz : gap j+ε≠0) (reg : DifferentiableAt ℝ (L j) y) :
    (netPoleLength L gap ε j y)⁻¹*pd n (netPoleLength L gap ε j) y/(2*netLapse L n y)=netShapeRate L n j y := by
  have der := length_square_partial reg (gap j+ε)⁻¹ n

  change (netPoleLength L gap ε j y)⁻¹*pd n (fun z=>(gap j+ε)⁻¹*Real.exp (2*L j z)) y/
    (2*netLapse L n y)=netD L n (L j) y
  rw [der,net_pd_from_frame L n (L j) y,netPoleLength]
  field_simp [nz,Real.exp_ne_zero,netLapse]; ring

/-- The raised first variation of the metric is minus the reciprocal gap.
Here the derivative is actually taken in the pencil parameter at the pole. -/
theorem net_pole_metric_variation (L : Fin 3 → V → ℝ) (gap : V) (j : Fin 3) (y : V) (nz : gap j≠0) :
    (netPoleLength L gap 0 j y)⁻¹*deriv (fun ε=>netPoleLength L gap ε j y) 0 = -(gap j)⁻¹ := by
  have hd := ((((hasDerivAt_id (0:ℝ)).const_add (gap j)).inv (by simpa using nz)).mul_const (Real.exp (2*L j y))).deriv
  change _ * deriv (fun ε=>(gap j+ε)⁻¹*Real.exp (2*L j y)) 0=_
  simp only [id_eq] at hd
  rw [hd]; simp [netPoleLength]; field_simp [nz,Real.exp_ne_zero]; ring

/-- The metric variation has distinct constant eigenvalues at distinct
horizontal spectral labels, and commutes with the physical diagonal shape. -/
theorem net_pole_shape_spectrum (L : Fin 3 → V → ℝ) (gap : V) (i j n : Fin 3) (y : V)
    (hi : gap i≠0) (hj : gap j≠0) (diff : gap i≠gap j) :
    let M := fun k => (netPoleLength L gap 0 k y)⁻¹*deriv (fun ε=>netPoleLength L gap ε k y) 0
    M i≠M j ∧
    Commute (diagonal (![M i,M j] : Fin 2→ℝ)) (diagonal (![netShapeRate L n i y,netShapeRate L n j y] : Fin 2→ℝ)) := by
  intro M
  constructor
  · dsimp [M]; rw [net_pole_metric_variation _ _ _ _ hi,net_pole_metric_variation _ _ _ _ hj]
    simpa using diff
  · change _*_=_*_
    simp only [diagonal_mul_diagonal]; ext k; simp [mul_comm]

/-- The explicit diagonal pole leaf form takes both signs at a middle
spectral label. Changing the pencil orientation interchanges those signs. -/
theorem net_middle_leaf_signs (L : Fin 3 → V → ℝ) (d : V) (n i j : Fin 3) (y : V)
    (lo : d i<d n) (hi : d n<d j) :
    let gap := fun m=> d m-d n
    netPoleLength L gap 0 i y<0 ∧ 0<netPoleLength L gap 0 j y := by
  dsimp [netPoleLength]; simp only [add_zero]
  exact ⟨mul_neg_of_neg_of_pos (inv_lt_zero.mpr (sub_neg.mpr lo)) (Real.exp_pos _),
    mul_pos (inv_pos.mpr (sub_pos.mpr hi)) (Real.exp_pos _)⟩

/-- At an extremal pole an orientation with positive gaps gives a positive
definite leaf form on both independent coordinates. -/
theorem net_extreme_leaf_positive (L : Fin 3 → V → ℝ) (gap : V) (i j : Fin 3) (y : V)
    (hi : 0<gap i) (hj : 0<gap j) (u v : ℝ) (nz : u≠0 ∨ v≠0) :
    0<netPoleLength L gap 0 i y*u^2+netPoleLength L gap 0 j y*v^2 := by
  have pi : 0<netPoleLength L gap 0 i y := by simpa [netPoleLength] using mul_pos (inv_pos.mpr hi) (Real.exp_pos (2*L i y))
  have pj : 0<netPoleLength L gap 0 j y := by simpa [netPoleLength] using mul_pos (inv_pos.mpr hj) (Real.exp_pos (2*L j y))
  rcases nz with hu|hv
  · exact add_pos_of_pos_of_nonneg (mul_pos pi (sq_pos_of_ne_zero hu)) (mul_nonneg pj.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg pi.le (sq_nonneg _)) (mul_pos pj (sq_pos_of_ne_zero hv))

/-- Full coupling gives a nonzero leaf differential of the lapse and a
nonzero shape determinant, with both individual leaf derivatives nonzero.
This assertion also covers null, nonzero differentials in Lorentz signature. -/
theorem net_coupled_pole_regular {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ k,DifferentiableAt ℝ (L k) y)
    (coupled : ∀ u v,u≠v → netD L u (L v) y≠0) {n i j : Fin 3}
    (ni : n≠i) (nj : n≠j) :
    netD L i (netLapse L n) y≠0 ∧ netD L j (netLapse L n) y≠0 ∧
      (diagonal (![netShapeRate L n i y,netShapeRate L n j y] : Fin 2→ℝ)).det≠0 := by
  rw [net_lapse_first i n (reg n),net_lapse_first j n (reg n),Matrix.det_diagonal]
  exact ⟨mul_ne_zero (Real.exp_ne_zero _) (coupled i n ni.symm),mul_ne_zero (Real.exp_ne_zero _) (coupled j n nj.symm),
    by simpa [Fin.prod_univ_two,netShapeRate] using mul_ne_zero (coupled n i ni) (coupled n j nj)⟩
end
end Ericksen.OneTwist
