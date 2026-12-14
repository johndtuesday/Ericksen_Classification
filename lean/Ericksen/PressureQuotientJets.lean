import Ericksen.ReciprocalCramerSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology PressureExpr

/-- The two partial derivatives of a quotient after the reciprocal substitution.
The s derivative carries the factor −z². -/
theorem reciprocal_quotient_jet (N D : PressureExpr ℝ) (u s : ℝ) (ns : s≠0)
    (nd : PressureExpr.read id u s⁻¹ D≠0) :
    let z:=s⁻¹;let E:=PressureExpr.read id u z
    HasDerivAt (fun t=>PressureExpr.read id t z N/PressureExpr.read id t z D) (E (pressureQuotientD true N D)/(E D)^2) u ∧
    HasDerivAt (fun t=>PressureExpr.read id u t⁻¹ N/PressureExpr.read id u t⁻¹ D) (-z^2*E (pressureQuotientD false N D)/(E D)^2) s := by
  intro z E
  obtain ⟨nu,nz⟩:=partials_correct N u z
  obtain ⟨du,dz⟩:=partials_correct D u z
  refine ⟨nu.div du nd,?_⟩
  have di:=hasDerivAt_inv ns
  have h:=(nz.div dz nd).comp s di
  convert h using 1
  change -z^2*(_*_ - _*_)/_=(_*_ - _*_)/_*_
  simp [z,div_eq_mul_inv];ring

/-- Value, u derivative and s derivative of one physical Cramer slope,
PressureExpr.read from its polynomial numerator and the common denominator. -/
theorem pressure_profile_jet (L K p q u s : ℝ) (g : (u,s)∈regularRankValues L K)
    (i : Fin 2) :
    let N:=if i=0 then pressureA L K p q else pressureK L K p q
    let D:=pressureDen L K
    let E:=PressureExpr.read id u s⁻¹
    let F:=pressureProfile L K (2*L+p) (2*K+q) i
    F (u,s)=E N/E D ∧
    HasDerivAt (fun t=>F (t,s)) (E (pressureQuotientD true N D)/(E D)^2) u ∧
    HasDerivAt (fun t=>F (u,t)) (-(s⁻¹)^2*E (pressureQuotientD false N D)/(E D)^2) s := by
  intro N D E F
  have eq (x y : ℝ) (good : (x,y)∈regularRankValues L K) : F (x,y)=PressureExpr.read id x y⁻¹ N/PressureExpr.read id x y⁻¹ D := by
    obtain ⟨_,a,k⟩:=pressure_cramer_quotients L K p q x y good
    have two : i=0 ∨ i=1:=by fin_cases i <;> decide
    rcases two with h|h <;> subst i
    · exact a
    · exact k
  have near:=(regular_rank_values_open L K).mem_nhds g
  have g₁:=(continuous_id.prodMk (continuous_const (y:=s))).continuousAt (x:=u) |>.tendsto
  have g₂:=((continuous_const (y:=u)).prodMk continuous_id).continuousAt (x:=s) |>.tendsto
  obtain ⟨du,ds⟩:=reciprocal_quotient_jet N D u s g.2.1.ne' (pressure_cramer_quotients L K p q u s g).1
  exact ⟨eq _ _ g,du.congr_of_eventuallyEq ((g₁.eventually near).mono fun t h=>eq t s h),
    ds.congr_of_eventuallyEq ((g₂.eventually near).mono fun t h=>eq u t h)⟩

end
end Ericksen.Plane.Dilation
