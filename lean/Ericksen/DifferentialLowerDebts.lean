import Ericksen.DifferentialJetRows

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

private theorem row_sum {n : ℕ} (a : Row n) (u v : Fin n → A) :
    row a (u+v)=row a u+row a v := by
  induction a with
  | nil => simp [row]
  | cons head tail ih =>
    obtain ⟨k,c⟩:=head
    simp only [row,Pi.add_apply,smul_add,ih]
    abel

private theorem second_sum (r : ℝ) (u v : Fin 18 → A) :
    secondRows r (u+v)=secondRows r u+secondRows r v := by
  funext j
  unfold secondRows
  simp only [Pi.add_apply]
  change row _ ((fun i=>u _)+(fun i=>v _)) - row _ ((fun i=>u _)+(fun i=>v _))=_
  rw [row_sum,row_sum]
  abel

/-- The second equations and the free-column kernel imply every lower debt
vanishes in the differential algebra, including the three retained rows. -/
theorem differential_lower_debt {d : V} {s : Fin 17 → A} {D : Fin 3 → Derivation ℝ A A}
    (sp : Spectrum d) (h : DifferentialFrameJet d s D) (j : Fin 27) :
    aeval s (lowerDebt d (geometricRhs d) j)=0 := by
  let E:=algebraJet D (fun k=>s (into17 (qIndex k)))
  let R:=fun k=>aeval (s ∘ into17) (Rpoly d (geometricRhs d) k)
  let V₀:=fun k=>row (tRight (ratio d) k) R
  let V₁:=fun k=>row (zRow (ratio d) k) (fun a=>s (tIndex a))
  have sum : E=V₀+V₁ := by
    funext k
    simpa only [E,V₀,V₁,R,Pi.add_apply,Epoly,map_add,aeval_rename,fibre_eval_row,aeval_X] using
      differential_second_evolution sp h k
  have rows : secondRows (ratio d) E=R := differential_second_rows h
  rw [sum,second_sum,module_second_kernel,add_zero] at rows
  simp only [lowerDebt,aeval_rename,map_sub,sub_eq_zero]
  apply (congrFun rows j).symm.trans
  apply Eq.trans _ (linear_second_rows (aeval (s ∘ into17) : Poly 15 →ₐ[ℝ] A).toLinearMap _ _ j).symm
  exact congrArg (fun v=>secondRows (ratio d) v j) (funext fun k=>(fibre_eval_row (s ∘ into17) _ _).symm)

end
end Ericksen.Plane
