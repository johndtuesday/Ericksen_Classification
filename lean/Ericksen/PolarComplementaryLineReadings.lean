import Ericksen.PolarFullResidualJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The physical principal projection of the spinning velocity along an actual test line. -/
def poleLineProjected {d c q U spinRate S e s} (g : DevelopedPolarFamily d c q U spinRate S) (i a : Fin 3)
    (z : PoleTestSite e s) (t : ℝ) :=
  (materialProjectorStress d (placed (poleTestFrame g z).chart) i (poleTestLine z t)).mulVec
    (fun k=>poleLineVelocity g k z t) a

/-- Projecting the strain residual gains the eigenvalue difference exactly. -/
theorem pole_projected_residual_eq (C P : Mat) (v : V) (d R : ℝ)
    (eig : P.mulVec (C.mulVec v)=d • P.mulVec v) (a : Fin 3) :
    (d-R)*P.mulVec v a=P.mulVec (C.mulVec v-R • v) a := by
  rw [mulVec_sub,mulVec_smul,eig];simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

/-- A separated complementary principal projection of the physical velocity
has radius-sized value and uniformly bounded transverse derivative. -/
theorem pole_other_line_projected_jet {d c q U spinRate S e s t δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (L : PoleIsolatedLabel g e i s δ B) (ts : t≤s)
    (phase : ∀ a : Fin 2,PoleLineJet poleTestRadius poleTestRadius (poleLinePhase (e:=e) (s:=t) g a))
    (j a : Fin 3) (other : j≠i) :
    PoleLineJet poleTestRadius poleTestRadius (poleLineProjected (e:=e) (s:=t) g j a) := by
  have thin:=ts.trans L.small
  have res:=pole_full_residual_line_jets pos inj g H thin phase
  have ratio:=(pole_energy_line_jets (e:=e) pos inj g H thin).2
  have gap (z : PoleTestSite e t) : δ≤|d j-poleLineRatio g z 0|:=by
    rw [pole_line_ratio_at_mark g H];exact (L.labels z.1.val (z.1.property.trans ts)).2 j other
  apply pole_complement_velocity_jet (P:=poleLineProjector g j a) (l:=poleLineResidual g) (d j)
    (pole_raw_projector_line_jet pos inj g H thin j a) res (pole_line_jet_const _ 1) ratio L.gap gap
  intro z
  have eq:=pole_material_spectral_germ (poleTestFrame g z) pos inj
  rw [show (poleTestFrame g z).chart.base.coords=_ from g.mark _] at eq
  have nz : d j-poleLineRatio g z 0≠0:=abs_pos.mp (L.gap.trans_le (gap z))
  have cont : ContinuousAt (fun u=>d j-poleLineRatio g z u) 0:=continuousAt_const.sub (ratio.regular z).continuousAt
  filter_upwards [(pole_test_line_tendsto z).eventually eq,cont.eventually_ne nz] with u sp nu
  rw [one_mul,eq_comm,inv_mul_eq_iff_eq_mul₀ nu]
  exact (pole_projected_residual_eq _ _ _ _ _ (sp.2.2 j (fun k=>poleLineVelocity g k z u)).1 a).symm

/-- On a separated cap the selected projected velocity has bounded
ordinary Cartesian derivatives by completeness of the physical projectors. -/
theorem pole_chosen_line_velocity_jet {d c q U spinRate S e s t δ B i} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (L : PoleIsolatedLabel g e i s δ B) (ts : t≤s)
    (phase : ∀ a : Fin 2,PoleLineJet poleTestRadius poleTestRadius (poleLinePhase (e:=e) (s:=t) g a))
    (a : Fin 3) : PoleLineJet 1 1 (poleLineProjected (e:=e) (s:=t) g i a) := by
  apply pole_selected_velocity_jet pole_test_radii i (fun j=>poleLineProjected g j a) (pole_velocity_line_jet g H a)
    (fun j other=>pole_other_line_projected_jet pos inj g H L ts phase j a other)
  intro z
  have eq:=pole_material_spectral_germ (poleTestFrame g z) pos inj
  rw [show (poleTestFrame g z).chart.base.coords=_ from g.mark _] at eq
  filter_upwards [(pole_test_line_tendsto z).eventually eq] with u sp
  simpa only [Finset.sum_apply] using congrFun (sp.1 (fun k=>poleLineVelocity g k z u)) a

end
end Ericksen.Plane.Dilation
