import Ericksen.PolarShellDecay

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A shell envelope bound on one hemisphere applies at every physical
point above it with the exact inverse-square spherical radius factor. -/
theorem pole_linear_tube_transport {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (law : PoleShellAmplitudeLaw g) (e C : ℝ)
    (shell : ∀ z : poleSide e,poleSideReading g z≤C*poleSideRadius z) (y : V)
    (side : 0<Real.cos e*Real.cos (tubeShellLabel ω y).val.1) :
    polePlaneAmplitude (poleDevelopedCartesian g y)*(Real.exp (tubeLogPolar y 1))^2≤C*Real.exp (y 0) := by
  let z : poleSide e:=⟨tubeShellLabel ω y,side⟩
  let r:=Real.exp (tubeLogPolar y 1)
  have h : polePlaneAmplitude (poleDevelopedCartesian g y)*r≤C*Real.sin z.val.val.1:=(law y).le.trans (shell z)
  have rad : r*Real.sin z.val.val.1=Real.exp (y 0):=(tube_log_polar_data.2 y).2.2.1
  calc
    _ = (polePlaneAmplitude (poleDevelopedCartesian g y)*r)*r:=by dsimp [r];ring
    _ ≤ _:=by simpa only [←rad,mul_assoc,mul_comm (Real.sin z.val.val.1) r] using mul_le_mul_of_nonneg_right h (show 0≤r from (Real.exp_pos _).le)

/-- The actual full relative orbit form in the posed Cartesian ruler. -/
def poleDevelopedForm {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (y : V) : V→L[ℝ]ℝ :=
  let f:=placed (g.frame y).chart
  let x:=tubeLogPosition y
  (poleVelocityForm (c.spatial.field (f x))).comp (fderiv ℝ f x)-poleVelocityForm ((polarRulerGenerator c.material U).field x)

/-- The full physical relative covector is horizontal on every nonzero-height
slab in the developed family. Positivity of both speeds follows from the actual
match and the fixed spectrum. -/
theorem pole_developed_horizontal {d : V} (pos : ∀ i,0<d i) {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (y : V) (height : y 2≠0) :
    poleDevelopedForm g y ((polarRulerGenerator c.material U).field (tubeLogPosition y))=0 := by
  let x:=tubeLogPosition y
  let f:=g.frame y
  let Y:=polarRulerGenerator c.material U
  have nz : Y.field x≠0:=by
    rw [pole_posed_velocity c.material U ort det ω spin (sc ▸ c.source_zero)];intro v
    exact height (congrFun v 2)
  have law:=(developed_frame_match g sc cd ort det spin phys y).self_of_nhds
  have hn : c.spatial.field f.point≠0:=by
    obtain ⟨k,_,bd⟩:=proper_matched_speed_bounds d pos
    have lo:=(bd f Y c.spatial law).2
    rw [show f.chart.base.coords=x from g.mark y] at lo
    intro z;rw [z,norm_zero,mul_zero] at lo;exact nz (norm_le_zero_iff.mp lo)
  apply pole_relative_horizontal _ _ _ _ nz
  · simpa only [x,←g.mark y] using hn
  · simpa only [g.mark] using law

/-- The full squared physical norm is controlled by the transverse amplitude
on the near-pole slab, uniformly in the angular label and in the finite chart. -/
theorem pole_developed_slab_norm {d : V} (pos : ∀ i,0<d i) {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (y : V) (ht : 1/2≤|y 2|) (rad : Real.exp (y 0)≤1) :
    let a:=fun i=>poleDevelopedForm g y (basisVector i)
    (a 0)^2+(a 1)^2+(a 2)^2≤(5+4*ω^2)*(polePlaneAmplitude (poleDevelopedCartesian g y))^2 := by
  intro a
  have nz : y 2≠0:=abs_pos.mp (by linarith)
  have hz:=pole_developed_horizontal pos g sc cd ort det spin phys y nz
  have radius : (tubeLogPosition y 0)^2+(tubeLogPosition y 1)^2≤1:=by
    simp only [tubeLogPosition,cyl,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
    nlinarith [sq_le_sq₀ (Real.exp_pos (y 0)).le zero_le_one |>.mpr rad]
  have bound:=pole_slab_covector_bound (poleDevelopedForm g y) c.material U ort det ω spin (sc ▸ c.source_zero) (tubeLogPosition y) ht radius hz
  have component (i : Fin 2) : poleDevelopedCartesian g y i=a i.castSucc:=by
    change poleDevelopedForm g y (sliceMap (basisVector i))=_
    congr 1;ext j;fin_cases i <;> fin_cases j <;> rfl
  simpa only [polePlaneAmplitude,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),component] using bound

end
end Ericksen.Plane.Dilation
