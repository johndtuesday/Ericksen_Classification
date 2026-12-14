import Ericksen.RotatingVectorEuler

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The physical centered unit-sphere profile in an arbitrary source ruler. -/
def vectorShellProfile (F : V→V) (q p : V) (U : Mat) (s t : ℝ) : V := F (shellPoint q U 1 s t)-p

/-- The target spin minus differentiation in the source rotation direction. -/
def angularMismatch (D : Generator 1) (ω : ℝ) (h : ℝ→ℝ→V) (s t : ℝ) : V :=
  D.rotation (h s t)-ω • deriv (h s) t

/-- The round spherical vector Laplacian in ordinary angular coordinates. -/
def roundAngularLaplacian (h : ℝ→ℝ→V) (s t : ℝ) : V :=
  deriv (deriv (fun u=>h u t)) s+(Real.cos s/Real.sin s) • deriv (fun u=>h u t) s+
    ((Real.sin s)^2)⁻¹ • deriv (deriv (h s)) t

/-- Cartesian C² regularity induces joint angular C² regularity, even at
a coordinate pole, where the parametrization need not be an immersion. -/
theorem vector_profile_regular (F : V→V) (q p : V) (U : Mat) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 F (shellPoint q U 1 z.1 z.2)) :
    ContDiffAt ℝ 2 (Function.uncurry (vectorShellProfile F q p U)) z := by
  apply contDiffAt_pi.mpr;intro i
  have h:=shell_profile_regular (fun y=>F y i-p i) q U 1 z ((contDiffAt_pi.mp reg i).sub contDiffAt_const)
  change ContDiffAt ℝ 2 (fun y : ℝ×ℝ=>((1:ℝ)^2)⁻¹*(F (shellPoint q U 1 y.1 y.2) i-p i)) z at h
  simpa only [one_pow,inv_one,one_mul] using h

/-- The derivative of a smooth vector curve and the derivative of its
first derivative can both be measured by any constant Cartesian covector. -/
theorem measured_curve_jets (l : V →L[ℝ] ℝ) (h : ℝ→V) (u : ℝ) (reg : ContDiffAt ℝ 2 h u) :
    deriv (fun t=>l (h t)) u=l (deriv h u) ∧ deriv (deriv (fun t=>l (h t))) u=l (deriv (deriv h) u) := by
  have d (t) (ht : DifferentiableAt ℝ h t) : HasDerivAt (fun v=>l (h v)) (l (deriv h t)) t:=
    l.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  have agree : deriv (fun t=>l (h t)) =ᶠ[𝓝 u] fun t=>l (deriv h t):=
    (reg.eventually (by norm_num)).mono fun t ht=>(d t (ht.differentiableAt (by decide))).deriv
  have dd : DifferentiableAt ℝ (deriv h) u:=((reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  exact ⟨(d u (reg.differentiableAt (by decide))).deriv,agree.deriv_eq.trans (l.hasFDerivAt.comp_hasDerivAt u dd.hasDerivAt).deriv⟩

/-- Applying the angular mismatch twice expands into two spatial spins,
two identical mixed terms, and the ordinary second longitude derivative. -/
theorem angular_mismatch_square (D : Generator 1) (ω : ℝ) (h : ℝ→ℝ→V) (s t : ℝ)
    (reg : ContDiffAt ℝ 2 (h s) t) :
    angularMismatch D ω (angularMismatch D ω h) s t=D.rotation (D.rotation (h s t))-
      (2*ω) • D.rotation (deriv (h s) t)+ω^2 • deriv (deriv (h s)) t := by
  have df:=(reg.differentiableAt (by decide)).hasDerivAt
  have dd : DifferentiableAt ℝ (deriv (h s)) t:=((reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have da:=((D.rotation.hasFDerivAt.comp_hasDerivAt t df).sub (dd.hasDerivAt.const_smul ω)).deriv
  change deriv (angularMismatch D ω h s) t=_ at da
  unfold angularMismatch at da ⊢
  rw [da,map_sub,map_smul];module

/-- The angular unit profile has C² meridional and azimuthal slices at
each jointly C² mark. -/
theorem vector_slice_regularity (h : ℝ→ℝ→V) (s t : ℝ) (reg : ContDiffAt ℝ 2 (Function.uncurry h) (s,t)) :
    ContDiffAt ℝ 2 (fun u=>h u t) s ∧ ContDiffAt ℝ 2 (h s) t :=
  ⟨reg.comp s (contDiffAt_id.prodMk contDiffAt_const),reg.comp t (contDiffAt_const.prodMk contDiffAt_id)⟩

end
end Ericksen.Plane.Dilation
