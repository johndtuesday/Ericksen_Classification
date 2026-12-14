import Ericksen.PolarProjectedVelocityJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics
/-- A shell mark in the cap together with one of the two Cartesian
horizontal coordinate directions in which it is differentiated. -/
def PoleTestSite (e s : ℝ) := {z : poleSide e // poleSideRadius z≤s} × Fin 2

/-- Physical cylindrical radius of the test mark. -/
def poleTestRadius {e s} (z : PoleTestSite e s) :=poleSideRadius z.1.val

/-- The actual based representative at the chosen unit-shell label. -/
def poleTestFrame {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (z : PoleTestSite e s) :=
  g.frame (poleUnitLabel z.1.val.val)

/-- Physical horizontal Cartesian line through the unit-shell mark. -/
def poleTestLine {e s} (z : PoleTestSite e s) (t : ℝ) : V :=
  tubeLogPosition (poleUnitLabel z.1.val.val)+t • basisVector z.2.castSucc

/-- The ordinary derivative on this test line equals the physical partial
derivative at the shell point, with no factor of cylindrical radius. -/
theorem pole_test_line_derivative {e s} (z : PoleTestSite e s) (f : V→ℝ)
    (df : DifferentiableAt ℝ f (tubeLogPosition (poleUnitLabel z.1.val.val))) :
    HasDerivAt (f ∘ poleTestLine z) (partialD z.2.castSucc f (tubeLogPosition (poleUnitLabel z.1.val.val))) 0 := by
  let p:=tubeLogPosition (poleUnitLabel z.1.val.val)
  have line : HasDerivAt (poleTestLine z) (basisVector z.2.castSucc) 0:=by
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (basisVector z.2.castSucc : V)).const_add p)
  exact df.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp [poleTestLine])

/-- Radii on every test cap are strictly positive and at most one. -/
theorem pole_test_radii {e s} (z : PoleTestSite e s) : poleTestRadius z∈Ioc (0:ℝ) 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi z.1.val.val.property.1.1 z.1.val.val.property.1.2,Real.sin_le_one _⟩

/-- Source velocity along the horizontal line in the fixed spin-adapted ruler. -/
def poleLineVelocity {d c q U spinRate S e s} (_g : DevelopedPolarFamily d c q U spinRate S) (a : Fin 3)
    (z : PoleTestSite e s) (t : ℝ) :=(polarRulerGenerator c.material U).field (poleTestLine z t) a

/-- Each entry of the actual physical material projector on the line. -/
def poleLineProjector {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (i a b : Fin 3)
    (z : PoleTestSite e s) (t : ℝ) :=materialProjectorStress d (placed (poleTestFrame g z).chart) i (poleTestLine z t) a b

/-- Each coordinate of the physical velocity has bounded value and
unscaled derivative on these lines. The derivative is constant along the line. -/
theorem pole_velocity_line_jet {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (a : Fin 3) : PoleLineJet 1 1 (poleLineVelocity (e:=e) (s:=s) g a) := by
  let Y:=polarRulerGenerator c.material U
  let A:=properIncrement Y
  have diff (z : PoleTestSite e s) : HasDerivAt (poleLineVelocity g a z) (A (basisVector z.2.castSucc) a) 0:=by
    have lin:=similarity_field_derivative Y (tubeLogPosition (poleUnitLabel z.1.val.val))
    have dx:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) a).hasFDerivAt.comp _ lin
    have hz:=pole_test_line_derivative z _ dx.differentiableAt
    apply hz.congr_deriv;unfold partialD;rw [dx.fderiv,one_smul];rfl
  refine ⟨fun z=>(diff z).differentiableAt,pole_uniform_value_bound (K:=1+|spinRate|) fun z=>?_,?_⟩
  · have eq : poleLineVelocity g a z 0=(poleShellSpeeds g z.1.val.val).1 a:=by simp [poleLineVelocity,poleShellSpeeds,poleTestLine]
    rw [eq];exact (show |(poleShellSpeeds g z.1.val.val).1 a|≤‖(poleShellSpeeds g z.1.val.val).1‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (poleShellSpeeds g z.1.val.val).1 a).trans (pole_shell_velocity_components g H _).2.2
  · apply pole_uniform_value_bound (K:=|A (basisVector 0) a|+|A (basisVector 1) a|)
    intro z;change |1*deriv _ 0|≤_;rw [one_mul,(diff z).deriv]
    rcases z with ⟨v,j⟩;fin_cases j <;> dsimp <;> linarith only [abs_nonneg (A (basisVector 0) a),abs_nonneg (A (basisVector 1) a)]

/-- On the half-radius cap every actual projector entry has a bounded value
and radius-weighted first derivative along both physical test directions. -/
theorem pole_raw_projector_line_jet {d c q U spinRate S e s} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (thin : s≤1/2)
    (i a b : Fin 3) : PoleLineJet poleTestRadius 1 (poleLineProjector (e:=e) (s:=s) g i a b) := by
  have df (z : PoleTestSite e s) : DifferentiableAt ℝ (fun x=>materialProjectorStress d (placed (poleTestFrame g z).chart) i x a b)
      (tubeLogPosition (poleUnitLabel z.1.val.val)):=by
    rw [←g.mark];exact (material_projector_smooth d _ i a b (poleTestFrame g z).chart.hasBase).differentiableAt (by simp)
  have diff (z : PoleTestSite e s):=pole_test_line_derivative z _ (df z)
  refine ⟨fun z=>(diff z).differentiableAt,pole_uniform_value_bound (K:=1) fun z=>?_,?_⟩
  · let f:=poleTestFrame g z
    have eq : poleLineProjector g i a b z 0=materialColumns f f.point i a*materialColumns f f.point i b:=by
      simp only [poleLineProjector,poleTestLine,zero_smul,add_zero];rw [←g.mark];exact congrArg (fun M : Mat=>M a b) (material_projector_at_mark f pos inj i)
    rw [eq,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (pole_ruler_entry_le_one (marked_director_grams f pos inj).1 i b)).trans (pole_ruler_entry_le_one (marked_director_grams f pos inj).1 i a)
  · have bound (j : Fin 2):=pole_tube_projector_words pos inj g H (1/2) 1 (by norm_num) (by norm_num) [j.castSucc] i a b
    choose K pK cap using bound
    apply pole_uniform_value_bound (K:=max (K 0) (K 1));intro z
    let v:=z.1.val.val
    have pr:=(pole_test_radii z).1
    have hz:=z.1.property.trans thin
    have B:=cap z.2 (poleTestRadius z) v.val.2 (Real.cos v.val.1) pr (le_min (pole_test_radii z).2 hz)
      ⟨pole_half_cap_height v hz,Real.abs_cos_le_one _⟩
    have lim : K z.2≤max (K 0) (K 1):=by rcases z with ⟨_,j⟩;fin_cases j <;> first | exact le_max_left .. | exact le_max_right ..
    rw [abs_mul,abs_of_pos pr]
    apply le_trans _ lim
    change poleTestRadius z*|deriv ((fun x=>materialProjectorStress d (placed (poleTestFrame g z).chart) i x a b) ∘ poleTestLine z) 0|≤_
    rw [(diff z).deriv]
    simpa only [List.length_cons,List.length_nil,zero_add,pow_one] using B

end
end Ericksen.Plane.Dilation
