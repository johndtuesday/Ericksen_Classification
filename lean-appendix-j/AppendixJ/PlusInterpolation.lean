import AppendixJ.PlusShear

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

variable {f : Poly 7} {a : ℂ}

theorem total_four (h : f.IsHomogeneous 4) {d : Fin 7 →₀ ℕ} (hd : d ∈ f.support) :
    d.degree = 4 := by
  by_contra ne
  exact (mem_support_iff.mp hd) (h.coeff_eq_zero ne)

theorem dilate (h : f.IsHomogeneous 4) (v : Fin 7 → ℂ) (t : ℂ) :
    eval (fun i => t*v i) f = t^4 * eval v f := by
  rw [eval_eq,eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have eq : ∑ i ∈ d.support, d i = 4 := total_four h hd
  rw [eq]
  ring

theorem plane_scale (h : f.IsHomogeneous 4) (a x y t : ℂ) :
    eval (collisionPlane a (t*x) (t*y)) f = t^4 * eval (collisionPlane a x y) f := by
  rw [← dilate h]
  refine congrArg (fun v => eval v f) ?_
  funext i
  fin_cases i <;> simp [collisionPlane] <;> ring

/-- On t=1, only the exponent of z₂ enters the variable of the
univariate polynomial. All other coordinates are constant. -/
def dehom (a : ℂ) (f : Poly 7) : Polynomial ℂ :=
  ∑ d ∈ f.support, Polynomial.C (coeff d f * ∏ i : Fin 6,
    collisionPlane a 1 1 i.succ ^ d i.succ) * Polynomial.X^(d 0)

theorem dehom_degree (h : f.IsHomogeneous 4) (a : ℂ) :
    (dehom a f).natDegree ≤ 4 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
    (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact (Finsupp.le_degree 0 d).trans (total_four h hd).le

theorem dehom_eval (a x : ℂ) (f : Poly 7) :
    (dehom a f).eval x = eval (collisionPlane a x 1) f := by
  rw [dehom,Polynomial.eval_finset_sum,eval_eq']
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have e (i : Fin 6) : collisionPlane a x 1 i.succ = collisionPlane a 1 1 i.succ := by
    fin_cases i <;> rfl
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Fin.prod_univ_succ (n := 6),show collisionPlane a x 1 0 = x from rfl]
  simp_rw [e]
  ring

/-- Exact interpolation at precisely the five samples used in
the progression calculation. -/
theorem five_values (h : f.IsHomogeneous 4)
    (samples : ∀ i : Fin 5, eval (collisionPlane a (i.val:ℂ) 1) f = (i.val:ℂ)^2) :
    ∀ x : ℂ, eval (collisionPlane a x 1) f = x^2 := by
  classical
  let g : Polynomial ℂ := dehom a f - Polynomial.X^2
  have d : g.natDegree ≤ 4 :=
    Polynomial.natDegree_sub_le _ _ |>.trans (max_le (dehom_degree h a)
      (by simp))
  have eq : g = 0 := by
    by_contra nz
    let j : Fin 5 ↪ ℂ := ⟨fun i => i.val,by
      intro x y e
      change (x.val:ℂ) = (y.val:ℂ) at e
      exact Fin.ext (by exact_mod_cast e)⟩
    have inc : Finset.univ.map j ⊆ g.roots.toFinset := by
      intro t mem
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
      rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
      change g.eval (i.val:ℂ) = 0
      unfold g
      rw [Polynomial.eval_sub,dehom_eval,samples,
        Polynomial.eval_pow,Polynomial.eval_X,sub_self]
    have b := (Finset.card_le_card inc).trans
      (Multiset.toFinset_card_le _ |>.trans ((Polynomial.card_roots' g).trans d))
    simp at b
  have ex : dehom a f = Polynomial.X^2 := sub_eq_zero.mp eq
  intro x
  rw [← dehom_eval,ex,Polynomial.eval_pow,Polynomial.eval_X]

end
end Ericksen.AppendixJ.Plus
