import Ericksen.ProperSectionCurvature
import Ericksen.SectionCalibration

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- The coefficient multiplying the zoom scale in the curvature of a
given proper field on a section. -/
def properSectionCoeff (Y : Generator 1) (u : V) (ε : ℝ) (X : P → V) (z : P) :=
  properCurvatureCoeff Y (properSectionVelocity Y u ε X z) (dir (basisVector 0) X z) (dir (basisVector 1) X z)

/-- Bounds for all fixed orders of the affine section velocities from
the actual position jets, bounded unscaled marks and bounded scales. -/
theorem proper_velocity_jets {S : Set P} (op : IsOpen S) (Y : Generator 1)
    (u : ℕ → V) (ε : ℕ → ℝ) (X : ℕ → P → V) (k : ℕ) (jets : UniformJets k S X)
    (bu : ∃ M : ℝ,0≤M ∧ ∀ n,‖u n‖≤M) (be : ∃ M : ℝ,0≤M ∧ ∀ n,‖ε n‖≤M) :
    UniformJets k S (fun n=>properSectionVelocity Y (u n) (ε n) (X n)) := by
  have ax:=jets.map op (properIncrement Y)
  have scaled : UniformJets k S (fun n z=>ε n • properIncrement Y (X n z)):=by
    apply UniformJets.pi op;intro i
    exact (UniformJets.param ε be).mul op (ax.map op (ContinuousLinearMap.proj i))
  exact (UniformJets.param u bu).add op scaled

/-- A positive lower bound for squared speed holds uniformly on the
entire bounded label disk on one tail. It follows from a nonzero limiting
base velocity, pointwise displacement limits and first position-jet bounds. -/
theorem proper_section_speed_floor (Y : Generator 1) (u : ℕ → V) (ε : ℕ → ℝ)
    (X : ℕ → P → V) (p : P) (r : ℝ) (v : V) (nv : v≠0)
    (cu : Tendsto u atTop (𝓝 v)) (small : Tendsto ε atTop (𝓝 0)) (jets : UniformJets 1 (ball p r) X)
    (lim : ∀ z∈ball p r,∃ w,Tendsto (fun n=>X n z) atTop (𝓝 w)) :
    let W:=fun n=>properSectionVelocity Y (u n) (ε n) (X n)
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n in atTop,∀ z∈ball p r,δ≤|dot (W n z) (W n z)| := by
  let W:=fun n=>properSectionVelocity Y (u n) (ε n) (X n)
  have vals:=proper_velocity_jets isOpen_ball Y u ε X 1 jets (bounded_sequence cu) (bounded_sequence small)
  have positive : 0<dot v v:=lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
    (fun e=>nv (dotProduct_self_eq_zero.mp e.symm))
  refine ⟨dot v v/2,half_pos positive,uniform_margin_on_ball (dot_family isOpen_ball vals vals) positive ?_ (fun _ _=>le_abs_self _)⟩
  intro z hz;obtain ⟨w,cw⟩:=lim z hz
  have vel : Tendsto (fun n=>W n z) atTop (𝓝 v):=by
    simpa only [W,properSectionVelocity,zero_smul,add_zero] using cu.add (small.smul ((properIncrement Y).continuous.continuousAt.tendsto.comp cw))
  exact tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp vel i).mul (tendsto_pi_nhds.mp vel i)

/-- On any moving family of sections with a uniform speed floor, every
order k of the curvature coefficient and connection is controlled by
position jets through k+1. -/
theorem proper_connection_jets {S : Set P} (op : IsOpen S) (Y : Generator 1)
    (u : ℕ → V) (ε : ℕ → ℝ) (X : ℕ → P → V) (k : ℕ) (jets : UniformJets (k+1) S X)
    (bu : ∃ M : ℝ,0≤M ∧ ∀ n,‖u n‖≤M) (be : ∃ M : ℝ,0≤M ∧ ∀ n,‖ε n‖≤M)
    (floor : Separated S (fun n z=>let W:=properSectionVelocity Y (u n) (ε n) (X n) z;dot W W)) :
    UniformJets k S (fun n=>properConnection Y (u n) (ε n) (X n)) ∧
    UniformJets k S (fun n=>properSectionCoeff Y (u n) (ε n) (X n)) := by
  let W:=fun n=>properSectionVelocity Y (u n) (ε n) (X n)
  let T:=fun i n=>dir (basisVector i) (X n)
  have VJ:=proper_velocity_jets op Y u ε X k jets.lower bu be
  have TJ (i : Fin 2) : UniformJets k S (T i):=jets.basisPartial i
  have inv:=(dot_family op VJ VJ).inv op floor
  have mixed (i : Fin 2):=dot_family op VJ (TJ i)
  have rot (i : Fin 2):=(TJ i).map op (properIncrement Y)
  constructor
  · apply UniformJets.pi op;intro i
    simpa only [properConnection,div_eq_mul_inv] using (mixed i).mul op inv
  · have R:=((dot_family op (rot 1) (TJ 0)).sub op (dot_family op (rot 0) (TJ 1))).mul op inv
    have B (i j : Fin 2):=(mixed i).mul op ((UniformJets.const 2).mul op (dot_family op VJ (rot j)))
    change UniformJets k S (fun n x=>properSectionCoeff Y (u n) (ε n) (X n) x)
    simpa only [properSectionCoeff,properCurvatureCoeff,div_eq_mul_inv,pow_two,_root_.mul_inv_rev,T] using
      R.sub op (((B 0 1).sub op (B 1 0)).mul op (inv.mul op inv))

end
end Ericksen.Plane.Dilation
