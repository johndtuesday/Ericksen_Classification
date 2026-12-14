import Ericksen.OffAxisPhysicalShell

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Removing one sixth of the constant source makes the shell equation
homogeneous without changing either angular derivative. -/
theorem shell_operator_center (q : ℝ → ℝ → ℝ) (ω K θ φ : ℝ) :
    shellOperator ω (fun a b=>q a b-K/6) θ φ=shellOperator ω q θ φ-K := by
  simp only [shellOperator,deriv_sub_const_fun,deriv_sub_const];ring

/-- A smooth covector on the angular chart supplies actual derivatives
of both coordinate partials. The same mixed derivative works in either order. -/
theorem shell_partial_jets (f : ℝ → ℝ → ℝ) (θ φ : ℝ) (reg : ContDiffAt ℝ 2 (Function.uncurry f) (θ,φ)) :
    let T:=fun s t=>deriv (fun a=>f a t) s;let P:=fun s t=>deriv (f s) t
    ∃ m : ℝ,HasDerivAt (fun a=>T a φ) (deriv (fun a=>T a φ) θ) θ ∧
      HasDerivAt (fun a=>P a φ) m θ ∧ HasDerivAt (T θ) m φ ∧
      HasDerivAt (P θ) (deriv (P θ) φ) φ ∧ HasDerivAt (f θ) (P θ φ) φ := by
  intro T P
  let F:=Function.uncurry f
  let e : ℝ × ℝ:=(1,0);let b : ℝ × ℝ:=(0,1)
  let z:=(θ,φ)
  have t (s t : ℝ) : HasDerivAt (fun a=>(a,t)) e s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have p (s t : ℝ) : HasDerivAt (fun a=>(s,a)) b t:=(hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have te : Function.uncurry T =ᶠ[𝓝 z] fun y=>fderiv ℝ F y e:=by
    filter_upwards [reg.eventually (by norm_num)] with y h
    have df : HasFDerivAt F (fderiv ℝ F y) y:=(h.differentiableAt (by decide)).hasFDerivAt
    exact (df.comp_hasDerivAt y.1 (t y.1 y.2)).deriv
  have pe : Function.uncurry P =ᶠ[𝓝 z] fun y=>fderiv ℝ F y b:=by
    filter_upwards [reg.eventually (by norm_num)] with y h
    have df : HasFDerivAt F (fderiv ℝ F y) y:=(h.differentiableAt (by decide)).hasFDerivAt
    exact (df.comp_hasDerivAt y.2 (p y.1 y.2)).deriv
  have gd:=(reg.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl
  have dt:=((gd.hasFDerivAt.clm_apply (hasFDerivAt_const e z)).congr_of_eventuallyEq te)
  have dp:=((gd.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).congr_of_eventuallyEq pe)
  have tt:=dt.comp_hasDerivAt θ (t θ φ);have pp:=dp.comp_hasDerivAt φ (p θ φ)
  have tp:=dt.comp_hasDerivAt φ (p θ φ);have pt:=dp.comp_hasDerivAt θ (t θ φ)
  have sym:=reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) e b
  refine ⟨fderiv ℝ (fderiv ℝ F) z e b,tt.congr_deriv tt.deriv.symm,?_,?_,pp.congr_deriv pp.deriv.symm,?_⟩
  · simpa [ContinuousLinearMap.comp_apply] using pt
  · simpa [ContinuousLinearMap.comp_apply,sym,F,z] using tp
  · exact ((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt φ (p θ φ)).differentiableAt.hasDerivAt

/-- The first multiplier identity on an off-pole chart, with actual
coordinate derivatives of the two fluxes. Its right-hand side retains the
signed angular rate and the square of the longitude derivative. -/
theorem shell_multiplier_divergence (f : ℝ → ℝ → ℝ) (ω θ φ : ℝ)
    (reg : ContDiffAt ℝ 2 (Function.uncurry f) (θ,φ)) (ns : Real.sin θ≠0)
    (eq : shellOperator ω f θ φ=0) :
    let T:=fun s t=>deriv (fun a=>f a t) s;let P:=fun s t=>deriv (f s) t
    deriv (fun s=>Real.sin s*T s φ*P s φ) θ+
      (1/2:ℝ)*deriv (fun t=>Real.sin θ*(6*f θ t^2-T θ t^2+((Real.sin θ^2)⁻¹+ω^2)*P θ t^2)) φ=
      5*ω*Real.sin θ*(P θ φ)^2 := by
  intro T P
  obtain ⟨m,tt,pt,tp,pp,df⟩:=shell_partial_jets f θ φ reg
  have first:=(((Real.hasDerivAt_sin θ).mul tt).mul pt).deriv
  have second:=(((((df.pow 2).const_mul 6).sub (tp.pow 2)).add ((pp.pow 2).const_mul ((Real.sin θ^2)⁻¹+ω^2))).const_mul (Real.sin θ)).deriv
  rw [first,second]
  change deriv (fun s=>T s φ) θ+Real.cos θ/Real.sin θ*T θ φ+((Real.sin θ^2)⁻¹+ω^2)*deriv (P θ) φ-5*ω*P θ φ+6*f θ φ=0 at eq
  simp only [Nat.cast_ofNat,pow_one] 
  linear_combination (norm:=field_simp [ns] <;> ring) Real.sin θ*P θ φ*eq
end
end Ericksen.Plane.Dilation
