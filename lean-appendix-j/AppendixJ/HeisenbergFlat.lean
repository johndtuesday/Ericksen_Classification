import AppendixJ.HeisenbergCenters

namespace Ericksen.AppendixJ

/-- Components of the Heisenberg bracket in the fixed basis of J.1.8. -/
def centerBracket (v w : ℂ) (x y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (w*(x 0*y 1-x 1*y 0) - v*(x 0*y 2-x 2*y 0) + (x 1*y 2-x 2*y 1)) • ![1,v,w]

/-- Every bracket is central. In particular each of the three terms in
the Jacobi identity vanishes separately. -/
theorem center_bracket_central (v w : ℂ) (x y z : Fin 3 → ℂ) :
    centerBracket v w (centerBracket v w x y) z = 0 := by
  funext i
  simp [centerBracket]
  left
  ring

/-- The diagonal ruler (a,1,c) as a complex bilinear metric. -/
def diagonalPair (a c : ℂ) (x y : Fin 3 → ℂ) : ℂ :=
  a*x 0*y 0 + x 1*y 1 + c*x 2*y 2

/-- Pairing with the center and a complementary covector. Their alternating
product is the coefficient of the bracket when the center is null. -/
def centerPair (a c v w : ℂ) (x : Fin 3 → ℂ) : ℂ := a*x 0 + v*x 1 + c*w*x 2

noncomputable def centerComplement (a v w : ℂ) (x : Fin 3 → ℂ) : ℂ := (w*x 1-v*x 2)/a

theorem center_bracket_coefficient {a c v w : ℂ} (ha : a ≠ 0) (null : a + v^2 + c*w^2 = 0)
    (x y : Fin 3 → ℂ) :
    centerBracket v w x y =
      (centerPair a c v w x * centerComplement a v w y -
        centerPair a c v w y * centerComplement a v w x) • ![1,v,w] := by
  unfold centerBracket
  congr 1
  dsimp [centerPair,centerComplement]
  field_simp [ha]
  linear_combination (x 1*y 2 - x 2*y 1) * null

/-- A single skew operator gives every left-invariant connection matrix,
with a scalar depending linearly on the first argument. -/
noncomputable def centerOperator (a c v w : ℂ) (y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  centerComplement a v w y • ![1,v,w] - centerPair a c v w y • ![0,w/a,-v/(a*c)]

noncomputable def centerConnection (a c v w : ℂ) (x y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  centerPair a c v w x • centerOperator a c v w y

/-- Linearity in both vector arguments for constant left-invariant fields. -/
theorem center_connection_bilinear (a c v w t : ℂ) (x y z : Fin 3 → ℂ) :
    centerConnection a c v w (t • x + y) z =
      t • centerConnection a c v w x z + centerConnection a c v w y z ∧
    centerConnection a c v w z (t • x + y) =
      t • centerConnection a c v w z x + centerConnection a c v w z y := by
  constructor <;> funext i <;>
    simp only [centerConnection,centerOperator,centerComplement,centerPair,Pi.smul_apply,
      Pi.add_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv] <;> ring

theorem center_connection_torsion {a c v w : ℂ} (ha : a ≠ 0) (null : a + v^2 + c*w^2 = 0)
    (x y : Fin 3 → ℂ) : centerConnection a c v w x y - centerConnection a c v w y x =
      centerBracket v w x y := by
  rw [center_bracket_coefficient ha null]
  funext i
  simp only [centerConnection,centerOperator,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem center_connection_metric {a c v w : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (x y z : Fin 3 → ℂ) :
    diagonalPair a c (centerConnection a c v w x y) z +
      diagonalPair a c y (centerConnection a c v w x z) = 0 := by
  simp [diagonalPair,centerConnection,centerOperator,centerPair,centerComplement]
  field_simp [ha,hc]; ring

/-- The connection operators commute; the derivative in a bracket
direction is zero because that direction is a null multiple of the center. -/
theorem center_connection_flat {a c v w : ℂ} (null : a + v^2 + c*w^2 = 0)
    (x y z : Fin 3 → ℂ) :
    centerConnection a c v w x (centerConnection a c v w y z) -
      centerConnection a c v w y (centerConnection a c v w x z) -
      centerConnection a c v w (centerBracket v w x y) z = 0 := by
  have linear (t : ℂ) (v' : Fin 3 → ℂ) : centerOperator a c v w (t • v') = t • centerOperator a c v w v' := by
    funext i
    simp only [centerOperator,centerPair,centerComplement,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have pair : centerPair a c v w (centerBracket v w x y) = 0 := by
    simp [centerPair,centerBracket]
    linear_combination (w*(x 0*y 1-x 1*y 0)-v*(x 0*y 2-x 2*y 0)+(x 1*y 2-x 2*y 1))*null
  simp only [centerConnection,linear,pair,zero_smul,sub_zero,smul_smul]
  rw [mul_comm (centerPair a c v w x)]
  exact sub_self _

/-- Both rulers are nondegenerate in the ordered chamber. The same bracket
admits the torsion-free, metric, flat connection above for each ruler. -/
theorem joint_center_flat_rulers {s u v w : ℂ} (hs : s ≠ 0) (hu : u ≠ 0)
    (null : jointNullCenter s u ![1,v,w]) :
    ∀ a c : ℂ, (a = 1 ∧ c = 1) ∨ (a = s ∧ c = u) →
      ∀ x y z : Fin 3 → ℂ,
      centerConnection a c v w x y - centerConnection a c v w y x = centerBracket v w x y ∧
      diagonalPair a c (centerConnection a c v w x y) z + diagonalPair a c y (centerConnection a c v w x z) = 0 ∧
      centerConnection a c v w x (centerConnection a c v w y z) -
        centerConnection a c v w y (centerConnection a c v w x z) -
        centerConnection a c v w (centerBracket v w x y) z = 0 := by
  intro a c ruler x y z
  have data : a ≠ 0 ∧ c ≠ 0 ∧ a + v^2+c*w^2 = 0 := by
    rcases ruler with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨one_ne_zero,one_ne_zero,by simpa using null.1⟩
    · exact ⟨hs,hu,by simpa using null.2⟩
  exact ⟨center_connection_torsion data.1 data.2.2 x y,
    center_connection_metric data.1 data.2.1 x y z, center_connection_flat data.2.2 x y z⟩

/-- Both displayed pressure readings annihilate every bracket. -/
theorem center_pressure_closed (v w : ℂ) (x y : Fin 3 → ℂ) :
    let z := centerBracket v w x y
    (-w)*z 1 + v*z 2 = 0 ∧ v*w*z 0 - v*z 2 = 0 := by
  simp [centerBracket]; constructor <;> ring

/-- The two pressure rows are independent when both normalized signs are
nonzero: the first and second coefficients already distinguish the rows. -/
theorem center_pressure_independent {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (a b : ℂ)
    (zero : ∀ z : Fin 3 → ℂ, a*(-w*z 1 + v*z 2) + b*(v*w*z 0-v*z 2) = 0) :
    a = 0 ∧ b = 0 := by
  have x := zero ![1,0,0]
  have y := zero ![0,1,0]
  simp [hv,hw] at x y
  exact ⟨y,x⟩

end Ericksen.AppendixJ
