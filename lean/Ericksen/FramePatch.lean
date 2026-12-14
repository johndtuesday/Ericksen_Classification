import Ericksen.FrameClosure
import Ericksen.FrameFlatness

namespace Ericksen.Frame
noncomputable section
open Set Filter Topology MvPolynomial Local Compatibility
open scoped ContDiff

private def jacobi (x : Vec 9) (v : Vec 27) (l : Fin 3) :=
  let der := fun (i : Fin 3) (j : Fin 9) => v (idx i j)
  let b := coeff x
  coeff (der 0) 1 2 l + coeff (der 1) 2 0 l + coeff (der 2) 0 1 l +
  ∑ m, (b 1 2 m * b 0 m l + b 2 0 m * b 1 m l + b 0 1 m * b 2 m l)

set_option maxHeartbeats 1600000 in
/-- The cyclic sum in the unit ruler gives the three Jacobi equations with
the same sign as the circuit. -/
theorem jacobi_curvature (x : Vec 9) (v : Vec 27) (l : Fin 3) :
    jacobi x v l = curvature (fun _ => 1) x v 0 1 2 l +
      curvature (fun _ => 1) x v 1 2 0 l + curvature (fun _ => 1) x v 2 0 1 l := by
  fin_cases l <;> simp [jacobi,curvature,gamma,Fin.sum_univ_three,coeff] <;> ring

private lemma eval_coeff (z : Vec 9) (i j k : Fin 3) :
    eval z (coeff X i j k) = coeff z i j k := by
  fin_cases i <;> fin_cases j <;> simp [coeff]

private lemma eval_gamma (z : Vec 9) (w : Vec 3) (i j k : Fin 3) :
    eval z (gamma w X i j k) = gamma w z i j k := by
  simp [gamma,Algebra.smul_def,eval_coeff]

private lemma eval_force (z : Vec 9) (a : Fin 2) (j : Fin 3) :
    eval z (force X a j) = force z a j := by fin_cases a <;> fin_cases j <;> simp [force]

private lemma order_map {T S : Type*} (f : T → S) (d : Vec 3) (J : Fin 3 → T)
    (R : Vec 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → T) (F : Fin 2 → Fin 3 → Fin 3 → T) :
    (fun i => f (orderRows d J R F i)) =
    orderRows d (fun i => f (J i)) (fun w i j k l => f (R w i j k l)) (fun a i j => f (F a i j)) := by
  funext i
  induction i using @Fin.addCases 3 18
  · simp only [orderRows,Fin.append_left,Fin.append_right]
  · rename_i i; induction i using @Fin.addCases 6 12
    · simp only [orderRows,Fin.append_left,Fin.append_right]
    · rename_i i; induction i using @Fin.addCases 6 6 <;> simp only [orderRows,Fin.append_left,Fin.append_right]

/-- All 21 geometric right-hand sides are quadratic in the bracket readings. -/
theorem rhs_quadratic (d : Vec 3) (v : Vec 9) (t : ℝ) :
    (fun j => eval (t • v) (geometricRhs d j)) = fun j => t^2 * eval v (geometricRhs d j) := by
  have cb (i j k) : coeff (t • v) i j k = t * coeff v i j k := by
    fin_cases i <;> fin_cases j <;> simp [coeff]
  have cg (w i j k) : gamma w (t • v) i j k = t * gamma w v i j k := by
    simp only [gamma,cb,smul_eq_mul]; ring
  have cf (a j) : force (t • v) a j = t * force v a j := by
    fin_cases a <;> fin_cases j <;> simp [force] <;> ring
  unfold geometricRhs
  rw [order_map (eval (t • v)),order_map (fun p => t^2 * eval v p)]
  simp only [map_neg,map_sum,map_add,map_sub,map_mul,eval_coeff,eval_gamma,eval_force,cb,cg,cf,
    mul_neg,Finset.mul_sum,mul_add,mul_sub]
  funext j
  simp only [Fin.sum_univ_three]
  ring_nf

/-- The two realized connections and two exact projector forces imply all
21 original geometric equations, before choosing any free derivative slots. -/
theorem initial_equations {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V) (x : V → Vec 9) (d : Vec 3)
    (source : Realization U e x (fun _ => 1)) (target : Realization U e x d)
    (p : Fin 2 → V → ℝ) (work : ∀ z ∈ U, ∀ a j, along (e j) (p a) z = force (x z) a j)
    (hp : ∀ z ∈ U, ∀ a, ContDiffAt ℝ 2 (p a) z) {z : V} (hz : z ∈ U)
    (hx : ∀ k, DifferentiableAt ℝ (fun y => x y k) z) (he : ∀ l, DifferentiableAt ℝ (e l) z)
    (hb : ∀ i j, bracket (e i) (e j) z = ∑ k, coeff (x z) i j k • e k z) :
    principal d (jet e x z) = fun j => eval (x z) (geometricRhs d j) := by
  have crv (w) (f : Realization U e x w) (i j k l) :=
    curvature_zero op e x w f hz hx he i j k l (hb i j)
  have jac (l) : jacobi (x z) (jet e x z) l = 0 := by
    rw [jacobi_curvature,crv _ source,crv _ source,crv _ source]
    norm_num
  have curls (a i j) := curl_of_potential op e x hz a (p a) (hp z hz a)
    (fun y hy => work y hy a) hx i j he (hb i j)
  unfold geometricRhs
  rw [order_map]
  simp only [map_neg,map_sum,map_add,map_sub,map_mul,eval_coeff,eval_gamma,eval_force]
  unfold principal
  funext s
  induction s using @Fin.addCases 3 18
  · rename_i l; simpa [orderRows] using (eq_neg_of_add_eq_zero_left (jac l))
  · rename_i s; induction s using @Fin.addCases 6 12
    · rename_i s
      obtain ⟨i,j,k,l,h⟩ : ∃ i j k l, curvatureSlots s = (i,j,k,l) := by
        obtain ⟨i,j,k,l⟩ := curvatureSlots s; exact ⟨i,j,k,l,rfl⟩
      simpa [orderRows,h] using (eq_neg_of_add_eq_zero_left (crv _ source i j k l))
    · rename_i s; induction s using @Fin.addCases 6 6
      · rename_i s
        rcases h : curvatureSlots s with ⟨i,j,k,l⟩
        simpa [orderRows,h] using (eq_neg_of_add_eq_zero_left (crv _ target i j k l))
      · rename_i s
        simpa only [orderRows,Fin.append_left,Fin.append_right] using curls (unpack (m := 2) (n := 3) s).1 (lo (unpack (m := 2) (n := 3) s).2) (hi (unpack (m := 2) (n := 3) s).2)

/-- Fixed-spectrum compatibility directly from the two realized connections
and two work primitives. No row or higher-jet identity is assumed. -/
theorem patch_compatibility {U : Set V} (op : IsOpen U) (e : Fin 3 → V → V) (x : V → Vec 9)
    (d : Vec 3) (spec : Spectrum d) (hx : ∀ z ∈ U, ∀ k, ContDiffAt ℝ ∞ (fun y => x y k) z)
    (he : ∀ z ∈ U, ∀ k, ContDiffAt ℝ ∞ (e k) z)
    (hb : ∀ z ∈ U, ∀ i j, bracket (e i) (e j) z = ∑ k, coeff (x z) i j k • e k z)
    (source : Realization U e x (fun _ => 1)) (target : Realization U e x d)
    (p : Fin 2 → V → ℝ) (hp : ∀ z ∈ U, ∀ a, ContDiffAt ℝ 2 (p a) z)
    (work : ∀ z ∈ U, ∀ a j, along (e j) (p a) z = force (x z) a j)
    {z : V} (hz : z ∈ U) (Q : MvPolynomial (Fin 17) ℂ)
    (hQ : Q ∈ reducedIdeal (circuit d (geometricRhs d))
      (seeds d (geometricRhs d) ∪ {P | ∃ i j l, P = defect (circuit d (geometricRhs d)) bracketPoly i j l})) :
    eval (fun j => (state17 e x z j : ℂ)) Q = 0 := by
  apply geometric_compatibility op spec hx he _ _ hz Q hQ
  · intro y hy p
    fin_cases p <;> exact hb y hy _ _
  · intro y hy
    exact initial_equations op e x d source target p work hp hy
      (fun j => (hx y hy j).differentiableAt (by simp)) (fun j => (he y hy j).differentiableAt (by simp))
      (hb y hy)

end
end Ericksen.Frame
