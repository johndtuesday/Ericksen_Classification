import Ericksen.PolarJetAlgebra
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix

private theorem abs_product {x y A B : ℝ} (a : |x|≤A) (b : |y|≤B) : |x*y|≤A*B := by
  rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

private theorem sum_three {v : V} {B : ℝ} (h : ∀ j,|v j|≤B) : |∑ j,v j|≤3*B := by
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => h j).trans_eq (by simp))

private theorem last_reading {c v : V} {M S : ℝ} (height : 1/2≤|c 2|)
    (h : |∑ j,c j*v j|≤S) (q : ∀ a : Fin 2, |c a.castSucc*v a.castSucc|≤M) :
    |v 2|≤2*(S+2*M) := by
  have id : c 2*v 2=(∑ j,c j*v j)-(c 0*v 0+c 1*v 1) := by rw [Fin.sum_univ_three]; ring
  have bd := (abs_sub (∑ j,c j*v j) (c 0*v 0+c 1*v 1)).trans
    (add_le_add h ((abs_add ..).trans (add_le_add (q 0) (q 1))))
  rw [←id,abs_mul] at bd
  linarith only [bd,mul_le_mul_of_nonneg_right height (abs_nonneg (v 2))]

/-- Ordered derivatives in two frozen Cartesian directions commute on a C² germ. -/
theorem pole_scaled_swap {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (r : ℝ) (a b : Fin 3) :
    poleJetD r a (poleJetD r b F) x = poleJetD r b (poleJetD r a F) x := by
  have sym : partialD a (partialD b F) x = partialD b (partialD a F) x := by
    simpa [partialD,Compatibility.along,Compatibility.bracket,sub_eq_zero] using
      Compatibility.commutes_on_scalar (fun _ => basisVector a) (fun _ => basisVector b) F x h
        (differentiableAt_const _) (differentiableAt_const _)
  rw [pole_scaled_second h,pole_scaled_second h,sym,mul_comm (poleStep r a)]

/-- Differentiate the exact orbital transport equation. The derivatives of all three
velocity coefficients contribute to the second-order identity. -/
theorem pole_transport_differentiated {F G : V → ℝ} {x : V} {r s : ℝ} {c : Fin 3 → V → ℝ}
    (f : ContDiffAt ℝ 2 F x) (g : DifferentiableAt ℝ G x) (dc : ∀ j,DifferentiableAt ℝ (c j) x)
    (eq : (fun y => ∑ j,c j y*poleJetD r j F y) =ᶠ[𝓝 x] fun y => s*G y) (a : Fin 3) :
    ∑ j,c j x*poleJetD r a (poleJetD r j F) x =
      s*poleJetD r a G x - ∑ j,poleJetD r a (c j) x*poleJetD r j F x := by
  have sum : poleJetD r a (fun y => ∑ j,c j y * poleJetD r j F y) x =
      ∑ j,poleJetD r a (fun y => c j y*poleJetD r j F y) x := by
    change poleStep r a * fderiv ℝ (fun y => ∑ j,c j y*poleJetD r j F y) x (basisVector a) = _
    rw [fderiv_sum (fun j _ => (dc j).mul (pole_scaled_diff f r j))]
    simp only [ContinuousLinearMap.sum_apply,Finset.mul_sum]; rfl
  have id := (pole_scaled_congr eq r a).self_of_nhds
  rw [sum,pole_scaled_mul (differentiableAt_const s) g] at id
  simp only [pole_scaled_mul (dc _) (pole_scaled_diff f r _),Finset.sum_add_distrib] at id
  have zero : poleJetD r a (fun _ => s) x=0 := by simp [poleJetD,partialD]
  rw [zero,zero_mul,zero_add] at id
  linarith only [id]

/-- Bounded horizontal two-jets of a group of scalar readings closed under the
spin law control their full anisotropic two-jets on a slab of absolute height at
least one half. The estimate is linear in the horizontal bound, including when
that bound tends to zero with the radius. -/
theorem pole_transport_horizontal_jets {I : Type*} {F : I → V → ℝ} {x : V} {r K B : ℝ}
    {c : Fin 3 → V → ℝ} {s : I → ℝ} {next : I → I}
    (pK : 0≤K) (pB : 0≤B) (reg : ∀ i,ContDiffAt ℝ 2 (F i) x)
    (dc : ∀ j,DifferentiableAt ℝ (c j) x) (height : 1/2≤|c 2 x|)
    (cv : ∀ j,|c j x|≤K) (cd : ∀ a j,|poleJetD r a (c j) x|≤K) (spin : ∀ i,|s i|≤K)
    (law : ∀ i, (fun y => ∑ j,c j y*poleJetD r j (F i) y) =ᶠ[𝓝 x] fun y => s i*F (next i) y)
    (val : ∀ i,|F i x|≤B) (first : ∀ i (a : Fin 2),|poleJetD r a.castSucc (F i) x|≤B)
    (second : ∀ i (a b : Fin 2),|poleJetD r a.castSucc (poleJetD r b.castSucc (F i)) x|≤B) :
    ∀ i, PoleScalarJet r x (F i) ((1+12*K)^2*(1+6*K)*B) := by
  let M := (1+6*K)*B
  let N := (1+12*K)*M
  have bM : B≤M := by dsimp [M]; nlinarith [mul_nonneg pK pB]
  have pM := pB.trans bM
  have mN : M≤N := by dsimp [N]; nlinarith [mul_nonneg pK pM]
  have pN := pM.trans mN
  have allFirst (i a) : |poleJetD r a (F i) x| ≤ M := by
    have eqv : (∑ j,c j x*poleJetD r j (F i) x) = s i*F (next i) x := (law i).self_of_nhds
    have ax := last_reading (M:=K*B) (S:=K*B) (c := fun j => c j x) (v := fun j => poleJetD r j (F i) x) height (by rw [eqv]; exact abs_product (spin i) (val (next i)))
      (fun a => abs_product (cv a.castSucc) (first i a))
    fin_cases a
    · exact (first i 0).trans bM
    · exact (first i 1).trans bM
    · exact ax.trans (by dsimp [M]; nlinarith only [pB])
  have solve (i a) {Q : ℝ} (hQ : M≤Q)
      (mixed : ∀ b : Fin 2, |poleJetD r a (poleJetD r b.castSucc (F i)) x|≤Q) :
      |poleJetD r a (poleJetD r 2 (F i)) x|≤12*K*Q := by
    have eq := pole_transport_differentiated (reg i) ((reg (next i)).differentiableAt (by decide)) dc (law i) a
    have sum : |∑ j,c j x*poleJetD r a (poleJetD r j (F i)) x| ≤ K*Q+3*(K*Q) := by
      rw [eq]; apply (abs_sub ..).trans
      exact add_le_add (abs_product (spin i) ((allFirst (next i) a).trans hQ))
        (sum_three fun j => abs_product (cd a j) ((allFirst i j).trans hQ))
    exact (last_reading height sum (fun b => abs_product (cv b.castSucc) (mixed b))).trans_eq (by ring)
  have hz (i) (a : Fin 2) : |poleJetD r a.castSucc (poleJetD r 2 (F i)) x|≤N :=
    (solve i a.castSucc le_rfl (fun b => (second i a b).trans bM)).trans (by dsimp [N]; linarith only [pM])
  have vh (i) (a : Fin 2) : |poleJetD r 2 (poleJetD r a.castSucc (F i)) x|≤N := by
    rw [pole_scaled_swap (reg i)]; exact hz i a
  let P := (1+12*K)*N
  have nP : N≤P := by dsimp [P]; nlinarith [mul_nonneg pK pN]
  have zz (i) : |poleJetD r 2 (poleJetD r 2 (F i)) x|≤P :=
    (solve i 2 mN (vh i)).trans (by dsimp [P]; linarith only [pN])
  have target : (1+12*K)^2*(1+6*K)*B=P := by dsimp [M,N,P];ring
  rw [target]
  intro i
  refine ⟨reg i,(val i).trans (bM.trans (mN.trans nP)),fun a => (allFirst i a).trans (mN.trans nP),?_⟩
  intro a b; fin_cases a <;> fin_cases b
  · exact (second i 0 0).trans (bM.trans (mN.trans nP))
  · exact (second i 0 1).trans (bM.trans (mN.trans nP))
  · exact (hz i 0).trans nP
  · exact (second i 1 0).trans (bM.trans (mN.trans nP))
  · exact (second i 1 1).trans (bM.trans (mN.trans nP))
  · exact (hz i 1).trans nP
  · exact (vh i 0).trans nP
  · exact (vh i 1).trans nP
  · exact zz i
end
end Ericksen.Plane.Dilation
