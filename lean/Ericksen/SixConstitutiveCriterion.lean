import Ericksen.RegularConstitutivePrimitive
import Ericksen.SixTrialGermDensity

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Six fixed pressure functions on an open isochoric region imply local
closedness of the work for any C³ energy at every point of its domain.
The density argument also covers critical points and branch boundaries. -/
theorem six_pressures_close_arbitrary_work {c : Chart} {U : Set V} (op : IsOpen U) (target : U ⊆ c.target)
    (vol : ∀ y ∈ U, (spatialB c y).det = 1) {p : Fin 6 → V → ℝ}
    (bal : ∀ y ∈ U, ∀ i, pressureBalances (elastic c (sixTrialEnergy i)) (p i) y)
    (W : Pair → ℝ) (sw : ∀ y ∈ U, ContDiffAt ℝ 3 W (tracePair (spatialB c y)))
    {x : V} (hx : x ∈ U) (v w : V) :
    fderiv ℝ (elasticWork c W) x v w = fderiv ℝ (elasticWork c W) x w v := by
  let F := elasticWork c W
  have smooth (y) (hy : y ∈ U) := elasticWork_smooth c W y (target hy) (sw y hy)
  have ct (a b : V) : ContinuousAt (fun y => fderiv ℝ F y a b) x :=
    ((((smooth x hx).fderiv_right (m := 0) (by decide)).clm_apply (contDiffAt_const (c := a))).clm_apply (contDiffAt_const (c := b))).continuousAt
  by_contra bad
  have nb : ∀ᶠ y in 𝓝 x, fderiv ℝ F y v w ≠ fderiv ℝ F y w v :=
    (((ct v w).sub (ct w v)).eventually_ne (sub_ne_zero.mpr bad)).mono fun _ h => sub_ne_zero.mp h
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) nb)
  have inside : Metric.ball x r ⊆ U := fun _ h => (sub h).1
  obtain ⟨z,hz,h⟩ := six_trial_dense_germs pos (inside.trans target) (fun y h => vol y (inside h)) (fun y h => bal y (inside h))
  have mem := inside hz
  have pressure : ∃ P : V → ℝ, pressureBalances (elastic c W) P z := by
    rcases h with ⟨q,fixed⟩ | ⟨j,reg⟩
    · exact constant_invariant_trial_pressure (target mem) fixed (bal z mem 0) (bal z mem 1) W
    · obtain ⟨P,_,hP⟩ := arbitrary_energy_regular_pressure (target mem) reg
        (Filter.mem_of_superset (op.mem_nhds mem) vol) W (sw z mem)
      exact ⟨P,hP⟩
  obtain ⟨P,eq⟩ := pressure
  have closed := symmetric_of_pressure (smooth z mem) ((pressure_iff_primitive _ _ _).mp eq) v w
  exact (sub hz).2 closed

/-- The six-test equivalence of Theorem 9.4 for the project's smooth
local chart. The energy may be C³ on any open invariant domain about the
marked strain. Isochoricity is required, and each real trial has its own
pressure on a possibly different initial neighborhood. -/
theorem incompressible_iff_six_trial_pressures (c : Chart) :
    incompressible c ↔ isochoric c ∧ ∀ i : Fin 6, ∃ p : V → ℝ,
      pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords) := by
  constructor
  · intro inc
    obtain ⟨p,h⟩ := six_physical_pressure_germs inc
    exact ⟨inc.1,fun i => ⟨p i,h.self_of_nhds i⟩⟩
  rintro ⟨iso,tests⟩
  choose p eq using tests
  have near := Filter.eventually_all.mpr (fun i => eventually_eventually_nhds.mpr (eq i))
  apply (incompressible_iff_closed_work c).mpr
  refine ⟨iso,?_⟩
  intro Ω W op value sw
  let o := placed c c.base.coords
  have tgt : o ∈ c.target := c.mapsTo _ c.hasBase
  have dom := (tracePair_smooth c o tgt).continuousAt.tendsto.eventually (op.mem_nhds value)
  obtain ⟨U,sub,ou,mem⟩ := mem_nhds_iff.mp (inter_mem (c.openTarget.mem_nhds tgt)
    ((spatial_isochoric_determinant iso).and (near.and dom)))
  filter_upwards [ou.mem_nhds mem] with y hy v w
  exact six_pressures_close_arbitrary_work ou (fun _ h => (sub h).1) (fun _ h => (sub h).2.1)
    (p := p) (fun _ h => (sub h).2.2.1) W (fun _ h => sw.contDiffAt (op.mem_nhds (sub h).2.2.2)) hy v w

end
end Ericksen.Variable
