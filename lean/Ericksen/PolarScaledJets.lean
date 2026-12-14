import Ericksen.PolarRemainderJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame

/-- Freeze the transverse length at the marked radius. The two horizontal directions have
weight r and the physical axial direction has weight one. -/
def poleStep (r : ℝ) (a : Fin 3) : ℝ := if a=2 then 1 else r

/-- Directional derivative in a frozen, rescaled Cartesian basis vector. -/
def poleJetD (r : ℝ) (a : Fin 3) (F : V → ℝ) (x : V) : ℝ :=
  poleStep r a * partialD a F x

/-- A single number bounds the value and all first and ordered second derivatives
in the frozen scaled basis at the marked point. -/
def PoleScalarJet (r : ℝ) (x : V) (F : V → ℝ) (A : ℝ) : Prop :=
  ContDiffAt ℝ 2 F x ∧ |F x| ≤ A ∧ (∀ a, |poleJetD r a F x| ≤ A) ∧
    ∀ a b, |poleJetD r a (poleJetD r b F) x| ≤ A

/-- A first frozen derivative of a twice differentiable germ is differentiable. -/
theorem pole_scaled_diff {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (r : ℝ) (a : Fin 3) :
    DifferentiableAt ℝ (poleJetD r a F) x :=
  (differentiableAt_const _).mul
    (((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl)

/-- The two frozen weights factor out of the ordered Cartesian second derivative. -/
theorem pole_scaled_second {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (r : ℝ) (a b : Fin 3) :
    poleJetD r a (poleJetD r b F) x = poleStep r a * poleStep r b * partialD a (partialD b F) x := by
  have db : DifferentiableAt ℝ (partialD b F) x :=
    ((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  change _ * fderiv ℝ (fun y => poleStep r b * partialD b F y) x _ = _
  rw [fderiv_const_mul db]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,partialD,mul_assoc]

/-- Frozen derivatives, including their second readings, depend only on the germ. -/
theorem pole_scaled_congr {F G : V → ℝ} {x : V} (h : F =ᶠ[𝓝 x] G) (r : ℝ) (a : Fin 3) :
    poleJetD r a F =ᶠ[𝓝 x] poleJetD r a G := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  change F =ᶠ[𝓝 y] G at hy
  simp only [poleJetD,partialD,hy.fderiv_eq]

/-- The scaled bound transfers across local equality. -/
theorem pole_jet_congr {F G : V → ℝ} {x : V} {r A : ℝ} (e : F =ᶠ[𝓝 x] G)
    (h : PoleScalarJet r x F A) : PoleScalarJet r x G A := by
  refine ⟨h.1.congr_of_eventuallyEq e.symm, e.self_of_nhds ▸ h.2.1,?_,?_⟩
  · intro a; rw [←(pole_scaled_congr e r a).self_of_nhds]; exact h.2.2.1 a
  · intro a b; rw [←(pole_scaled_congr (pole_scaled_congr e r b) r a).self_of_nhds]; exact h.2.2.2 a b

/-- Enlarging the common scalar bound preserves all orders. -/
theorem pole_jet_mono {F : V → ℝ} {x : V} {r A B : ℝ} (h : PoleScalarJet r x F A)
    (p : A≤B) : PoleScalarJet r x F B :=
  ⟨h.1,h.2.1.trans p,fun a => (h.2.2.1 a).trans p,fun a b => (h.2.2.2 a b).trans p⟩

/-- Frozen Leibniz rule at a differentiability point. -/
theorem pole_scaled_mul {F G : V → ℝ} {x : V} (f : DifferentiableAt ℝ F x)
    (g : DifferentiableAt ℝ G x) (r : ℝ) (a : Fin 3) :
    poleJetD r a (fun y => F y * G y) x = poleJetD r a F x * G x + F x * poleJetD r a G x := by
  simp [poleJetD,partialD,fderiv_mul f g]; ring

/-- Frozen differentiation is additive at a common differentiability point. -/
theorem pole_scaled_add {F G : V → ℝ} {x : V} (f : DifferentiableAt ℝ F x)
    (g : DifferentiableAt ℝ G x) (r : ℝ) (a : Fin 3) :
    poleJetD r a (fun y => F y + G y) x = poleJetD r a F x + poleJetD r a G x := by
  simp [poleJetD,partialD,fderiv_add f g,mul_add]

/-- The second product rule has two mixed terms, in either order of the frozen directions. -/
theorem pole_scaled_mul_second {F G : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 F x)
    (hg : ContDiffAt ℝ 2 G x) (r : ℝ) (a b : Fin 3) :
    poleJetD r a (poleJetD r b (fun y => F y * G y)) x =
      (poleJetD r a (poleJetD r b F) x * G x + poleJetD r b F x * poleJetD r a G x) +
      (poleJetD r a F x * poleJetD r b G x + F x * poleJetD r a (poleJetD r b G) x) := by
  have eq : poleJetD r b (fun y => F y * G y) =ᶠ[𝓝 x] fun y => poleJetD r b F y * G y + F y * poleJetD r b G y := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with y f g
    exact pole_scaled_mul (f.differentiableAt (by decide)) (g.differentiableAt (by decide)) _ _
  have f := hf.differentiableAt (by decide)
  have g := hg.differentiableAt (by decide)
  have df := pole_scaled_diff hf r b
  have dg := pole_scaled_diff hg r b
  rw [(pole_scaled_congr eq r a).self_of_nhds,pole_scaled_add (df.mul g) (f.mul dg),
    pole_scaled_mul df g,pole_scaled_mul f dg]

end
end Ericksen.Plane.Dilation
