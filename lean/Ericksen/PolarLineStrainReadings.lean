import Ericksen.PolarPhysicalTestLines
import Ericksen.PolarMaterialSpectralGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

open Asymptotics

/-- Physical Gram on a Cartesian line through the mark. -/
def poleLineGram {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (z : PoleTestSite e s) (t : ℝ) : Mat :=
  pullMetric (placed (poleTestFrame g z).chart) (poleTestLine z t)

/-- The source squared speed on a physical test line. -/
def poleLineSourceEnergy {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (z : PoleTestSite e s) (t : ℝ) :=
  let v:=fun a=>poleLineVelocity g a z t
  dot v v

/-- Squared speed pulled back through the actual strain. -/
def poleLineTargetEnergy {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (z : PoleTestSite e s) (t : ℝ) :=
  let v:=fun a=>poleLineVelocity g a z t
  dot v ((poleLineGram g z t).mulVec v)

/-- Physical Rayleigh quotient along the line. -/
def poleLineRatio {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (z : PoleTestSite e s) (t : ℝ) :=
  poleLineTargetEnergy g z t/poleLineSourceEnergy g z t

/-- The energy-weighted relative phase, written without division by the
target speed. Its value is the Cartesian strain residual C v minus R v. -/
def poleLineResidual {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (a : Fin 3) (z : PoleTestSite e s) (t : ℝ) :=
  (poleLineGram g z t).mulVec (fun k=>poleLineVelocity g k z t) a-poleLineRatio g z t*poleLineVelocity g a z t

/-- The test line stays in the fixed chart germ; the spectral identities
hold along it at both signs of height. -/
theorem pole_test_line_tendsto {e s} (z : PoleTestSite e s) :
    Tendsto (poleTestLine z) (𝓝 0) (𝓝 (tubeLogPosition (poleUnitLabel z.1.val.val))) := by
  have h : Continuous (poleTestLine z):=continuous_const.add (continuous_id.smul continuous_const)
  simpa [poleTestLine] using (h.continuousAt (x:=0)).tendsto

/-- All Gram entries have uniformly bounded radius-weighted derivatives,
by the local spectral decomposition and the physical projector bounds. -/
theorem pole_gram_line_jet {d c q U spinRate S e s} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (thin : s≤1/2) (a b : Fin 3) :
    PoleLineJet poleTestRadius 1 (fun (z : PoleTestSite e s) t=>poleLineGram g z t a b) := by
  let f:=fun i (z : PoleTestSite e s) t=>d i*poleLineProjector g i a b z t
  have h (i) : PoleLineJet poleTestRadius 1 (f i):=pole_line_jet_mul_unit (pole_line_jet_const _ _) (pole_raw_projector_line_jet pos inj g H thin i a b)
  apply pole_line_jet_congr (pole_line_jet_sum Finset.univ f (fun i _=>h i));intro z
  have eq:=pole_material_spectral_germ (poleTestFrame g z) pos inj
  rw [show (poleTestFrame g z).chart.base.coords=_ from g.mark _] at eq
  filter_upwards [(pole_test_line_tendsto z).eventually eq] with t ht
  simpa only [Finset.sum_apply,f] using (ht.2.1 a b).symm

/-- Source energy is bounded away from zero at every half-cap mark. -/
theorem pole_line_source_floor {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (thin : s≤1/2) (z : PoleTestSite e s) : 1/4≤poleLineSourceEnergy g z 0 := by
  let v:=(poleShellSpeeds g z.1.val.val).1
  have h : 1/2≤|v 2|:=by rw [show v 2=_ from (pole_shell_velocity_components g H _).1];exact pole_half_cap_height _ (z.1.property.trans thin)
  have eq : (fun a=>poleLineVelocity g a z 0)=v:=by ext a;simp [poleLineVelocity,poleShellSpeeds,poleTestLine,v]
  rw [poleLineSourceEnergy,eq];change _≤dotProduct v v
  rw [dotProduct,Fin.sum_univ_three]
  nlinarith only [(sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _)).mpr h,sq_abs (v 2),sq_nonneg (v 0),sq_nonneg (v 1)]

/-- At the mark the line quotient is precisely the isolated physical
speed ratio used to fix the label in the preceding stage. -/
theorem pole_line_ratio_at_mark {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (z : PoleTestSite e s) : poleLineRatio g z 0=poleShellRatio g z.1.val.val := by
  let y:=poleUnitLabel z.1.val.val
  let f:=g.frame y
  let v:=(poleShellSpeeds g z.1.val.val).1
  have eq : (fun a=>poleLineVelocity g a z 0)=v:=by ext a;simp [v,poleLineVelocity,poleShellSpeeds,poleTestLine]
  have push:= (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y).self_of_nhds
  have act : fderiv ℝ (placed f.chart) f.chart.base.coords v=(poleShellSpeeds g z.1.val.val).2:=by simpa only [v,poleShellSpeeds,←g.mark] using push
  simp only [poleLineRatio,poleLineSourceEnergy,poleLineTargetEnergy,eq]
  change dot v (_ *ᵥ v)/dot v v=_
  congr 1
  change dotProduct v ((pullMetric (placed f.chart) (poleTestLine z 0)).mulVec v)=_
  rw [show poleTestLine z 0=f.chart.base.coords by simp [poleTestLine,f,y,g.mark],marked_strain_pairing,act];rfl

/-- Both physical energies and their quotient are bounded at radius
scale, without requiring a derivative bound for a signed director. -/
theorem pole_energy_line_jets {d c q U spinRate S e s} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (thin : s≤1/2) :
    PoleLineJet poleTestRadius 1 (poleLineTargetEnergy (e:=e) (s:=s) g) ∧
      PoleLineJet poleTestRadius 1 (poleLineRatio (e:=e) (s:=s) g) := by
  have vel (j):=pole_regular_to_scaled (@pole_test_radii e s) (pole_velocity_line_jet g H j)
  have sm {f : Fin 3→PoleTestSite e s→ℝ→ℝ} (h : ∀ j,PoleLineJet poleTestRadius 1 (f j)) :
      PoleLineJet poleTestRadius 1 (fun z t=>∑ j,f j z t):=by
    simpa only [Finset.sum_apply] using pole_line_jet_sum Finset.univ f (fun j _=>h j)
  have en : PoleLineJet poleTestRadius 1 (poleLineSourceEnergy (e:=e) (s:=s) g):=sm (fun j=>pole_line_jet_mul_unit (vel j) (vel j))
  have tgt : PoleLineJet poleTestRadius 1 (poleLineTargetEnergy (e:=e) (s:=s) g):=sm fun a=>
    pole_line_jet_mul_unit (vel a) (sm fun b=>pole_line_jet_mul_unit (pole_gram_line_jet pos inj g H thin a b) (vel b))
  have inv:=pole_line_jet_inv en (by norm_num : (0:ℝ)<1/4) fun z=>(pole_line_source_floor g H thin z).trans (le_abs_self _)
  exact ⟨tgt,by simpa only [poleLineRatio,div_eq_mul_inv] using pole_line_jet_mul_unit tgt inv⟩

end
end Ericksen.Plane.Dilation
