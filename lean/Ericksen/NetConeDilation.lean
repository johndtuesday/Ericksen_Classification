import Ericksen.NetDefectSlice
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Pulling a polynomial back by a fixed weighted scale commutes with evaluation. -/
theorem net_scale_substitute (t : ℂ) (x : Fin 9 → ℂ) (p : MvPolynomial (Fin 9) ℂ) :
    eval x (eval₂Hom C (fun j => C (t^netStateWeight j) * X j) p) =
      eval (fun j => t^netStateWeight j * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,MvPolynomial.eval₂Hom_X',eval_C,eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,hp]

/-- The restriction of any defining polynomial to a weighted ray is an
ordinary one-variable complex polynomial in the scale. -/
theorem net_scale_ray (x : Fin 9 → ℂ) (p : MvPolynomial (Fin 9) ℂ) (t : ℂ) :
    Polynomial.eval t (eval₂Hom Polynomial.C (fun j =>
      Polynomial.X^netStateWeight j * Polynomial.C (x j)) p) =
      eval (fun j => t^netStateWeight j * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,MvPolynomial.eval₂Hom_X',eval_C,eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,hp]

/-- Every complex weighted dilation preserves the patch cone. Positive real
scales suffice in the defining physical image; the assertion includes scale zero. -/
theorem net_patch_cone_dilation {U : Set V} {S : V → Vec 9} {x : Fin 9 → ℂ}
    (hx : x ∈ netPatchCone U S) (c : ℂ) :
    (fun j => c^netStateWeight j * x j) ∈ netPatchCone U S := by
  intro p hp
  have positive (t : ℝ) (ht : 0 < t) : eval (fun j => (t : ℂ)^netStateWeight j*x j) p = 0 := by
    rw [←net_scale_substitute]
    apply hx
    rintro _ ⟨y,hy,r,hr,rfl⟩
    rw [net_scale_substitute]
    apply hp
    refine ⟨y,hy,t*r,mul_pos ht hr,?_⟩
    funext j
    simp [mul_pow,mul_assoc]
  let q : Polynomial ℂ := eval₂Hom Polynomial.C (fun j => Polynomial.X^netStateWeight j * Polynomial.C (x j)) p
  have zero : q=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    exact (net_scale_ray x p (t : ℂ)).trans (positive t ht)
  rw [←net_scale_ray]
  change q.eval c=0
  simp [zero]

/-- The vertex belongs to the cone of every nonempty physical sampling set. -/
theorem net_patch_vertex {U : Set V} (hU : U.Nonempty) (S : V → Vec 9) :
    (0 : Fin 9 → ℂ) ∈ netPatchCone U S := by
  obtain ⟨y,hy⟩ := hU
  let x := fun j => ((S y j : ℝ) : ℂ)
  have mem : x ∈ netScaledImage U S := ⟨y,hy,1,one_pos,by simp [x]⟩
  have coll := net_patch_cone_dilation (zeroLocus_vanishingIdeal_le _ mem) 0
  have wt (j : Fin 9) : netStateWeight j ≠ 0 := by simp [netStateWeight]; split <;> decide
  simpa [wt] using coll
end
end Ericksen.OneTwist
