import Ericksen.ConnectionRadialTransport

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

open MeasureTheory
/-- A parallel path on the closed segment admits a differentiable time
extension with its true velocity at both endpoints. -/
theorem transport_time_extension (B : Arc (V→L[ℝ]V)) (w : V) :
    ∃ v : ℝ→V,v 0=w ∧ ∀ t : UnitTime,v t=transportSolution B w t ∧
      HasDerivAt v (B t (v t)) t := by
  let U:=transportSolution B w
  let F:=(pathLinearAction (I:=UnitTime) (E:=V) (F:=V)) B U
  let f (s : ℝ):=F (clampTime s)
  have cf : Continuous f:=F.continuous.comp continuous_projIcc
  let v (t : ℝ):=w+∫ s in (0:ℝ)..t,f s
  refine ⟨v,by simp [v],?_⟩
  intro t
  have agree : v t=U t := (DFunLike.congr_fun ((transport_solution_iff B w U).mp rfl) t).symm
  have d:=intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 (t:ℝ))
    (cf.stronglyMeasurableAtFilter _ _) (cf.continuousAt (x:=(t:ℝ)))
  refine ⟨agree,?_⟩
  have value : f t=B t (v t) := by simp only [f,show clampTime t=t from projIcc_of_mem _ t.property,agree];rfl
  exact value ▸ d.const_add w

/-- The integral kernel of a continuous forcing path is recovered from
a time derivative on the closed segment, with the initial value removed. -/
theorem segment_fundamental_law {g : ℝ→V} {f : Arc V}
    (d : ∀ t : UnitTime,HasDerivAt g (f t) t) (t : UnitTime) :
    volterra f t=g t-g 0 := by
  have c:=f.continuous.comp (continuous_projIcc (a:=(0:ℝ)) (b:=1) (h:=zero_le_one))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (c.intervalIntegrable ..)
  intro x hx
  rw [uIcc_of_le t.property.1] at hx
  have small : x∈Icc (0:ℝ) 1:=⟨hx.1,hx.2.trans t.property.2⟩
  change HasDerivAt g (f (clampTime x)) x
  rw [show clampTime x=⟨x,small⟩ from projIcc_of_mem _ small];exact d ⟨x,small⟩

/-- Flatness along this single segment makes the endpoint derivative of
parallel transport equal to the connection applied to the transported
vector. This proves every transverse direction, including at q=0. -/
theorem flat_segment_endpoint (A : V→ParallelCoefficient) (s : ContDiff ℝ 1 A) (z w q : V)
    (flat : ∀ t : UnitTime,parallelSystemFlatAt A (z+(t:ℝ) • q)) :
    let P:=fun x=>connectionTransport A s.continuous z w x (1:UnitTime)
    DifferentiableAt ℝ P q ∧ ∀ h,fderiv ℝ P q h=A (z+q) h (P q) := by
  intro P
  let B:=connectionSegment A s.continuous z
  let U:=connectionTransport A s.continuous z w
  obtain ⟨du,var⟩:=transport_endpoint_variation A s z w q
  let ev:=ContinuousMap.evalCLM ℝ (1:UnitTime) (M:=V)
  have dep:=HasFDerivAt.comp (𝕜:=ℝ) (f:=U) (g:=(ev : Arc V → V)) (g':=ev) q (ContinuousLinearMap.hasFDerivAt ev) du.hasFDerivAt
  refine ⟨dep.differentiableAt,?_⟩
  intro h
  obtain ⟨v,_,dv⟩:=transport_time_extension (B q) w
  let path (t : ℝ):=z+t • q
  let g (t : ℝ):=t • (A (path t) h (v t))
  let Y : Arc V:=⟨fun t=>(t:ℝ) • (A (path t) h (U q t)),by
    apply continuous_subtype_val.smul
    exact ((s.continuous.comp (continuous_const.add (continuous_subtype_val.smul continuous_const))).clm_apply
      continuous_const).clm_apply (U q).continuous⟩
  have gy (t : UnitTime) : g t=Y t := by change (t:ℝ) • (A (path t) h (v t))=_;rw [(dv t).1];rfl
  let F:=(pathLinearAction (I:=UnitTime) (E:=V) (F:=V)) (B q) Y+(pathLinearAction (I:=UnitTime) (E:=V) (F:=V)) (fderiv ℝ B q h) (U q)
  have dyn (t : UnitTime) : HasDerivAt g (F t) t := by
    have da:=(s.differentiable le_rfl (path t)).hasFDerivAt.comp_hasDerivAt (t:ℝ)
      (((hasDerivAt_id (t:ℝ)).smul_const q).const_add z)
    have dh:=((ContinuousLinearMap.apply ℝ (V→L[ℝ]V) h).hasFDerivAt.comp_hasDerivAt (t:ℝ) da)
    have d:=(hasDerivAt_id (t:ℝ)).smul (dh.clm_apply (dv t).2)
    apply d.congr_deriv
    simp only [one_smul]
    change (t:ℝ) • (fderiv ℝ A (path t) q h (v t) + A (path t) h (B q t (v t))) +
      (A (path t) h (v t))=B q t (Y t) + (fderiv ℝ B q h t) (U q t)
    have c:=flat t q h (v t)
    change fderiv ℝ A (path t) q h (v t)+A (path t) h (B q t (v t)) =
      fderiv ℝ A (path t) h q (v t)+B q t (A (path t) h (v t)) at c
    rw [c,←gy,(connection_segment_derivative A s z q).2 h t,show U q t=v t from (dv t).1.symm]
    simp only [g,path,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_add]
    abel
  have cand : Y=transportKernel (B q) Y+transportKernel (fderiv ℝ B q h) (U q) := by
    apply ContinuousMap.ext
    intro t
    have eq:=segment_fundamental_law dyn t
    rw [show g 0=0 by simp [g],sub_zero,gy] at eq
    simpa only [F,map_add,ContinuousMap.add_apply] using eq.symm
  have value:=DFunLike.congr_fun (transport_variation_unique (B q) (var h) cand) (1:UnitTime)
  change fderiv ℝ (ev ∘ U) q h=_
  rw [dep.fderiv]
  simpa [Y,path,P,U,ev] using value

end
end Ericksen.Variable
