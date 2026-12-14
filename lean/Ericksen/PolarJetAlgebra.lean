import Ericksen.PolarScaledJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame

private theorem bound_mul {x y a b : ℝ} (h : |x|≤a) (k : |y|≤b) : |x*y|≤a*b := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem scaled_const_zero (r c : ℝ) (a : Fin 3) : poleJetD r a (fun _ => c) = fun _ => 0 := by
  funext y; simp [poleJetD,partialD]

/-- A constant scalar has zero derivative readings. -/
theorem pole_jet_const (r : ℝ) (x : V) (c : ℝ) : PoleScalarJet r x (fun _ => c) |c| := by
  refine ⟨contDiffAt_const,le_rfl,?_,?_⟩ <;> simp [scaled_const_zero]

/-- The cost of adding scaled two-jets is the sum of their individual bounds. -/
theorem pole_jet_add {F G : V → ℝ} {r A B : ℝ} {x : V}
    (h : PoleScalarJet r x F A) (k : PoleScalarJet r x G B) :
    PoleScalarJet r x (fun y => F y + G y) (A+B) := by
  refine ⟨h.1.add k.1,(abs_add ..).trans (add_le_add h.2.1 k.2.1),?_,?_⟩
  · intro a; rw [pole_scaled_add (h.1.differentiableAt (by decide)) (k.1.differentiableAt (by decide))]
    exact (abs_add ..).trans (add_le_add (h.2.2.1 a) (k.2.2.1 a))
  · intro a b
    have e : poleJetD r b (fun y => F y+G y) =ᶠ[𝓝 x] fun y => poleJetD r b F y + poleJetD r b G y := by
      filter_upwards [h.1.eventually (by decide),k.1.eventually (by decide)] with y hf hg
      exact pole_scaled_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)) _ _
    rw [(pole_scaled_congr e r a).self_of_nhds,pole_scaled_add (pole_scaled_diff h.1 r b) (pole_scaled_diff k.1 r b)]
    exact (abs_add ..).trans (add_le_add (h.2.2.2 a b) (k.2.2.2 a b))

/-- Uniform scaled derivative bounds multiply with a factor four for the four
terms in the ordered second product rule. -/
theorem pole_jet_mul {F G : V → ℝ} {r A B : ℝ} {x : V}
    (h : PoleScalarJet r x F A) (k : PoleScalarJet r x G B) :
    PoleScalarJet r x (fun y => F y * G y) (4*(A*B)) := by
  have z := mul_nonneg ((abs_nonneg _).trans h.2.1) ((abs_nonneg _).trans k.2.1)
  refine ⟨h.1.mul k.1,(bound_mul h.2.1 k.2.1).trans (by linarith),?_,?_⟩
  · intro a; rw [pole_scaled_mul (h.1.differentiableAt (by decide)) (k.1.differentiableAt (by decide))]
    calc
      _ ≤ _ := abs_add ..
      _ ≤ A*B+A*B := add_le_add (bound_mul (h.2.2.1 a) k.2.1) (bound_mul h.2.1 (k.2.2.1 a))
      _ ≤ _ := by linarith
  · intro a b; rw [pole_scaled_mul_second h.1 k.1]
    apply (abs_add ..).trans
    apply (add_le_add (abs_add ..) (abs_add ..)).trans
    calc
      _ ≤ (A*B+A*B)+(A*B+A*B) :=
        add_le_add (add_le_add (bound_mul (h.2.2.2 a b) k.2.1) (bound_mul (h.2.2.1 b) (k.2.2.1 a)))
          (add_le_add (bound_mul (h.2.2.1 a) (k.2.2.1 b)) (bound_mul h.2.1 (k.2.2.2 a b)))
      _ = _ := by ring

/-- A positive lower bound of one half on the scalar denominator controls its
reciprocal two-jet. The estimate uses both differentiated reciprocal identities. -/
theorem pole_jet_inv {F : V → ℝ} {r A : ℝ} {x : V}
    (h : PoleScalarJet r x F A) (floor : 1/2 ≤ F x) :
    PoleScalarJet r x (fun y => (F y)⁻¹) (2+4*A+16*A^2) := by
  let G := fun y => (F y)⁻¹
  have pos : 0 < F x := by linarith
  have nn := (abs_nonneg _).trans h.2.1
  have reg : ContDiffAt ℝ 2 G x := h.1.inv pos.ne'
  have val : |G x| ≤ 2 := by
    rw [show |G x|=(F x)⁻¹ from abs_of_pos (inv_pos.mpr pos),inv_eq_one_div,div_le_iff₀ pos]; linarith
  have eq : (fun y => F y * G y) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [h.1.continuousAt.eventually_ne pos.ne'] with y hy
    exact mul_inv_cancel₀ hy
  have cancel (v : ℝ) {C : ℝ} (u : |F x * v| ≤ C) : |v| ≤ 2*C := by
    rw [abs_mul,abs_of_pos pos] at u
    nlinarith only [u,mul_le_mul_of_nonneg_right floor (abs_nonneg v)]
  have one (a : Fin 3) : |poleJetD r a G x| ≤ 4*A := by
    have id := (pole_scaled_congr eq r a).self_of_nhds
    rw [pole_scaled_mul (h.1.differentiableAt (by decide)) (reg.differentiableAt (by decide))] at id
    rw [scaled_const_zero] at id
    change poleJetD r a F x * G x + F x * poleJetD r a G x = 0 at id
    have w : F x * poleJetD r a G x = -(poleJetD r a F x * G x) := by linarith only [id]
    have m := bound_mul (h.2.2.1 a) val
    have k : |F x * poleJetD r a G x| ≤ A*2 := by rw [w,abs_neg]; exact m
    linarith only [cancel _ k]
  refine ⟨reg,val.trans (by nlinarith [sq_nonneg A]),fun a => (one a).trans (by nlinarith [sq_nonneg A]),?_⟩
  intro a b
  have id := (pole_scaled_congr (pole_scaled_congr eq r b) r a).self_of_nhds
  rw [pole_scaled_mul_second h.1 reg] at id
  have zero : poleJetD r a (poleJetD r b (fun _ => (1:ℝ))) x=0 := by simp [scaled_const_zero]
  rw [zero] at id
  have w : F x * poleJetD r a (poleJetD r b G) x =
      -((poleJetD r a (poleJetD r b F) x * G x + poleJetD r b F x * poleJetD r a G x) +
        poleJetD r a F x * poleJetD r b G x) := by linarith only [id]
  have k : |F x * poleJetD r a (poleJetD r b G) x| ≤ (A*2+A*(4*A))+A*(4*A) := by
    rw [w,abs_neg]
    exact (abs_add ..).trans (add_le_add ((abs_add ..).trans (add_le_add (bound_mul (h.2.2.2 a b) val)
      (bound_mul (h.2.2.1 b) (one a)))) (bound_mul (h.2.2.1 a) (one b)))
  nlinarith only [cancel _ k]

end
end Ericksen.Plane.Dilation
