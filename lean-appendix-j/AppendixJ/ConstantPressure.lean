import AppendixJ.ConstantClassification

namespace Ericksen.AppendixJ
variable {s u v w : ℂ}

theorem center_nonzero_entries (spec : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) : v ≠ 0 ∧ w ≠ 0 := by
  have g : 1+v^2+w^2 = 0 := by simpa using null.1
  have d : s+v^2+u*w^2 = 0 := by simpa using null.2
  constructor
  · intro z; rw [z] at g d
    apply spec.ca
    linear_combination u*g-d
  · intro z; rw [z] at g d
    apply spec.ab
    linear_combination d-g

/-- The three twist slots are nonzero on the entire nonvertex orbit. -/
theorem constant_all_twisting (spec : SimpleRuler s 1 u) {x : Fin 17 → ℂ}
    (jet : ConstantJet s u x) (nz : x ≠ 0) : x 6 ≠ 0 ∧ x 4 ≠ 0 ∧ x 2 ≠ 0 := by
  obtain ⟨pivot,v,w,null,eq⟩ := constant_jet_normal_form spec jet nz
  obtain ⟨vn,wn⟩ := center_nonzero_entries spec null
  refine ⟨pivot,?_,?_⟩
  · rw [eq]; simp [heisenbergState,pivot,vn]
  · rw [eq]; simp [heisenbergState,pivot,wn]

/-- Real coordinates would give a real null first column, even if the
scale used to describe the state was initially complex. -/
theorem no_real_constant_jet (spec : SimpleRuler s 1 u) (x : Fin 17 → ℝ)
    (jet : ConstantJet s u (fun i => (x i : ℂ))) : x = 0 := by
  by_contra nz
  have nx : (fun i => (x i : ℂ)) ≠ 0 := by
    intro eq
    exact nz (funext fun i => Complex.ofReal_eq_zero.mp (congrFun eq i))
  obtain ⟨pivot,v,w,null,eq⟩ := constant_jet_normal_form spec jet nx
  let b : Fin 3 → ℝ := ![x 6,x 7,x 8]
  have bn : b ≠ 0 := by
    intro zero
    exact pivot (Complex.ofReal_eq_zero.mpr (congrFun zero 0))
  apply no_real_joint_center b bn (s := s) (u := u)
  have a := congrFun eq 7
  have c := congrFun eq 8
  simp [heisenbergState] at a c
  have g : 1+v^2+w^2 = 0 := by simpa using null.1
  have d : s+v^2+u*w^2 = 0 := by simpa using null.2
  constructor <;> simp [b,a,c]
  · linear_combination (x 6 : ℂ)^2*g
  · linear_combination (x 6 : ℂ)^2*d

/-- A null covector orthogonal to a null center in the first metric
is a multiple of its metric dual. The pairing is complex bilinear. -/
theorem null_covector_parallel {x y z : ℂ} (center : 1+v^2+w^2 = 0)
    (perp : x+v*y+w*z = 0) (null : x^2+y^2+z^2 = 0) :
    y = v*x ∧ z = w*x := by
  have cross : w*y-v*z = 0 := by
    apply pow_eq_zero (n := 2)
    linear_combination (y^2+z^2)*center - null + (x-v*y-w*z)*perp
  constructor
  · linear_combination y*center-v*perp-w*cross
  · linear_combination z*center-w*perp+v*cross

/-- The Vandermonde obstruction in the normalized center chart.
The inverse squared norm on the second ruler is nonzero. -/
theorem center_inverse_norm (spec : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) : 1/s+v^2+w^2/u ≠ 0 := by
  have g : 1+v^2+w^2 = 0 := by simpa using null.1
  have d : s+v^2+u*w^2 = 0 := by simpa using null.2
  intro bad
  have h : u+s*u*v^2+s*w^2 = 0 := by
    field_simp [spec.a,spec.c] at bad
    linear_combination bad
  apply mul_ne_zero (sub_ne_zero.mpr spec.ab) (sub_ne_zero.mpr spec.ca.symm)
  linear_combination h-s*(u+1)*g+s*d

/-- The two inverse null conditions and annihilation of the commutator
are incompatible for a nonzero covector at a simple spectrum. -/
theorem joint_null_annihilator_zero (spec : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) {x y z : ℂ}
    (perp : x+v*y+w*z = 0) (first : x^2+y^2+z^2 = 0)
    (second : x^2/s+y^2+z^2/u = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨rfl,rfl⟩ := null_covector_parallel (by simpa using null.1) perp first
  have zero : x^2*(1/s+v^2+w^2/u) = 0 := by
    simp only [div_eq_mul_inv] at second ⊢
    linear_combination second
  have x0 : x = 0 := pow_eq_zero ((mul_eq_zero.mp zero).resolve_right (center_inverse_norm spec null))
  simp [x0]

/-- Every nontrivial combination of the two pressure rows fails at
least one inverse null test. This includes every complex row ratio. -/
theorem center_pressure_separation (spec : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) (a b : ℂ)
    (first : (b*v*w)^2+(-a*w)^2+((a-b)*v)^2 = 0)
    (second : (b*v*w)^2/s+(-a*w)^2+((a-b)*v)^2/u = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨vn,wn⟩ := center_nonzero_entries spec null
  obtain ⟨x,y,_⟩ := joint_null_annihilator_zero spec null (by ring) first second
  exact ⟨by simpa [wn] using y,by simpa [vn,wn] using x⟩

end Ericksen.AppendixJ
