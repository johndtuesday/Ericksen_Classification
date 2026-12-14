import Ericksen.RegularInvariantBall

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- First variations of the three Cartesian strain invariants at a diagonal
state, along any differentiable matrix curve. The curve can leave the
diagonal immediately, and the eigenvalues may coincide. -/
theorem diagonal_invariant_rates {G:ℝ→Mat} {s:ℝ} {d:V} {Z:Mat}
    (jets:∀ i j,HasDerivAt (fun t=>G t i j) (Z i j) s) (atMark:G s=diagonal d) :
    HasDerivAt (fun t=>(G t).trace) (Z 0 0+Z 1 1+Z 2 2) s ∧
    HasDerivAt (fun t=>(G t).adjugate.trace)
      ((d 1+d 2)*Z 0 0+(d 0+d 2)*Z 1 1+(d 0+d 1)*Z 2 2) s ∧
    HasDerivAt (fun t=>(G t).det) (d 1*d 2*Z 0 0+d 0*d 2*Z 1 1+d 0*d 1*Z 2 2) s := by
  refine ⟨?_,?_,?_⟩
  · simpa [Matrix.trace,Fin.sum_univ_three] using ((jets 0 0).add (jets 1 1)).add (jets 2 2)
  · have j:=(((jets 0 0).mul (jets 1 1)).add ((jets 0 0).mul (jets 2 2)) |>.add ((jets 1 1).mul (jets 2 2))
      |>.sub ((jets 0 1).mul (jets 1 0)) |>.sub ((jets 0 2).mul (jets 2 0)) |>.sub ((jets 1 2).mul (jets 2 1)))
    convert j using 1
    · funext t;simp [Matrix.trace,Fin.sum_univ_three,adjugate_fin_three];ring
    · simp [atMark,Matrix.diagonal];ring
  · have j:=(((jets 0 0).mul (jets 1 1)).mul (jets 2 2)
      |>.sub (((jets 0 0).mul (jets 1 2)).mul (jets 2 1))
      |>.sub (((jets 0 1).mul (jets 1 0)).mul (jets 2 2))
      |>.add (((jets 0 1).mul (jets 1 2)).mul (jets 2 0))
      |>.add (((jets 0 2).mul (jets 1 0)).mul (jets 2 1))
      |>.sub (((jets 0 2).mul (jets 1 1)).mul (jets 2 0)))
    convert j using 1
    · funext t;rw [det_fin_three]
    · simp [atMark,Matrix.diagonal];ring

/-- At a double stretch the two invariant rates satisfy I₂′ = d I₁′ on
every isochoric curve, even at a splitting of the double eigenspace.
At a triple stretch both rates vanish. -/
theorem repeated_invariant_rates {G:ℝ→Mat} {s d e:ℝ} {Z:Mat} (nz:d≠0)
    (jets:∀ i j,HasDerivAt (fun t=>G t i j) (Z i j) s) (atMark:G s=diagonal ![d,d,e])
    (vol:∀ᶠ t in 𝓝 s,(G t).det=(G s).det) :
    deriv (fun t=>(G t).adjugate.trace) s=d*deriv (fun t=>(G t).trace) s ∧
    (e=d → deriv (fun t=>(G t).trace) s=0 ∧ deriv (fun t=>(G t).adjugate.trace) s=0) := by
  obtain ⟨a,b,c⟩:=diagonal_invariant_rates jets atMark
  have vc:=c.unique ((hasDerivAt_const s _).congr_of_eventuallyEq vol)
  rw [b.deriv,a.deriv]
  change d*e*Z 0 0+d*e*Z 1 1+d*d*Z 2 2=0 at vc
  change ((d+e)*Z 0 0+(d+e)*Z 1 1+(d+d)*Z 2 2=_) ∧ _
  have h : e*Z 0 0+e*Z 1 1+d*Z 2 2=0:=by
    apply (mul_eq_zero.mp (show d*(e*Z 0 0+e*Z 1 1+d*Z 2 2)=0 from by linear_combination vc)).resolve_left nz
  constructor
  · linear_combination h
  · intro eq;subst e
    have tr:Z 0 0+Z 1 1+Z 2 2=0:=(mul_eq_zero.mp (show d*(Z 0 0+Z 1 1+Z 2 2)=0 from by linear_combination h)).resolve_left nz
    exact ⟨tr,by change (d+d)*Z 0 0+(d+d)*Z 1 1+(d+d)*Z 2 2=0;linear_combination 2*d*tr⟩
end
end Ericksen.Variable
