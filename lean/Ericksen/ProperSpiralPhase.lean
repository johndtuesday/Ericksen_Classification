import Ericksen.ProperCurvatureJets
import Ericksen.ProperZoomPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

private theorem aligned_plane_zero (g : Motion) (r σ : ℝ) (v : V) (axis : v=σ • g.Q.mulVec (basisVector 2)) (w : P) :
    dot v (cylinderPlane g r w)=0:=by
  rw [axis]
  change dotProduct (σ • g.Q.mulVec _) (r • g.Q.mulVec (horizontalInclusion w))=0
  rw [smul_dotProduct,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,g.orthogonal,one_mulVec]
  simp [dotProduct,horizontalInclusion_apply,basisVector,Fin.sum_univ_three]

/-- On an aligned spiral section the limiting translation is orthogonal
to every developed section derivative. The actual finite proper connections
therefore tend to zero when their positions and unscaled velocities converge. -/
theorem proper_connection_spiral_limit {S : Set P} (op : IsOpen S) (Y : Generator 1)
    (u : ℕ → V) (ε : ℕ → ℝ) (X : ℕ → P → V) (g : Motion) (r σ M L : ℝ) (p : P)
    (v : V) (axis : v=σ • g.Q.mulVec (basisVector 2)) (nv : v≠0)
    (cu : Tendsto u atTop (𝓝 v)) (small : Tendsto ε atTop (𝓝 0)) (jets : UniformJets 2 S X)
    (lim : ∀ x∈S,Tendsto (fun n=>X n x) atTop (𝓝 (cylinderPlane g r (planar M L x-planar M L p)))) :
    ∀ x∈S,Tendsto (fun n=>properConnection Y (u n) (ε n) (X n) x) atTop (𝓝 0) := by
  intro x hx
  let E:=cylinderPlane g r
  let a:=fun z=>planar M L z-planar M L p
  have da : DifferentiableAt ℝ a x:=(planar_area M L x).1.sub_const _
  have de:=E.hasFDerivAt.comp x da.hasFDerivAt
  have df:=derivative_limit_of_jets op jets lim hx
  have cv : Tendsto (fun n=>properSectionVelocity Y (u n) (ε n) (X n) x) atTop (𝓝 v):=by
    simpa only [properSectionVelocity,zero_smul,add_zero] using cu.add (small.smul ((properIncrement Y).continuous.continuousAt.tendsto.comp (lim x hx)))
  have prod {f h : ℕ → V} {a b : V} (l : Tendsto f atTop (𝓝 a)) (k : Tendsto h atTop (𝓝 b)) :
      Tendsto (fun n=>dot (f n) (h n)) atTop (𝓝 (dot a b)):=
    tendsto_finset_sum _ fun i _=>(tendsto_pi_nhds.mp l i).mul (tendsto_pi_nhds.mp k i)
  apply tendsto_pi_nhds.mpr;intro i
  have dv:=((ContinuousLinearMap.apply ℝ V (basisVector i : P)).continuous.continuousAt.tendsto.comp df)
  change Tendsto (fun n=>dir (basisVector i) (X n) x) atTop (𝓝 (fderiv ℝ (E ∘ a) x (basisVector i))) at dv
  rw [de.fderiv] at dv
  have h:=(prod cv dv).div (prod cv cv) (fun e=>nv (dotProduct_self_eq_zero.mp e))
  simpa only [ContinuousLinearMap.comp_apply,aligned_plane_zero g r σ v axis,zero_div,E] using h

/-- The section's actual unscaled connection and its curvature divided by
ε on a common tail. The input disk is the one extracted from the analytic
tangent, and every fixed derivative order uses this same radius and tail. -/
theorem proper_spiral_section_estimates (Y : Generator 1) (u : ℕ → V) (ε : ℕ → ℝ)
    (X : ℕ → P → V) (g : Motion) (r σ M L : ℝ) (p : P) (R : ℝ)
    (v : V) (axis : v=σ • g.Q.mulVec (basisVector 2)) (nv : v≠0)
    (cu : Tendsto u atTop (𝓝 v)) (small : Tendsto ε atTop (𝓝 0))
    (jets : ∀ k,UniformJets k (ball p R) X)
    (lim : ∀ x∈ball p R,Tendsto (fun n=>X n x) atTop (𝓝 (cylinderPlane g r (planar M L x-planar M L p)))) :
    let C:=fun n=>properConnection Y (u n) (ε n) (X n)
    let A:=fun n=>properSectionCoeff Y (u n) (ε n) (X n)
    (∀ x∈ball p R,Tendsto (fun n=>C n x) atTop (𝓝 0)) ∧
    ∃ N : ℕ,(∀ n≥N,∀ z∈ball p R,curl (phaseJac (C n) z)=ε n*A n z) ∧
      ∀ k,UniformJets k (ball p R) (fun n=>C (n+N)) ∧ UniformJets k (ball p R) (fun n=>A (n+N)) := by
  refine ⟨proper_connection_spiral_limit isOpen_ball Y u ε X g r σ M L p v axis nv cu small (jets 2) lim,?_⟩
  obtain ⟨δ,pδ,tail⟩:=proper_section_speed_floor Y u ε X p R v nv cu small (jets 1) (fun z hz=>⟨_,lim z hz⟩)
  obtain ⟨N,hN⟩:=eventually_atTop.mp tail
  refine ⟨N,?_,?_⟩
  · intro n hn z hz
    apply proper_connection_curvature Y (u n) (ε n) (X n) ((jets 2).regular n z hz)
    intro zero;have h:=hN n hn z hz;dsimp only at h;rw [zero] at h;simp [dot] at h;linarith
  · intro k
    let i:=fun n : ℕ=>n+N
    apply proper_connection_jets isOpen_ball Y (u ∘ i) (ε ∘ i) (X ∘ i) k ((jets (k+1)).reindex i)
    · obtain ⟨B,b,e⟩:=bounded_sequence cu;exact ⟨B,b,fun n=>e (i n)⟩
    · obtain ⟨B,b,e⟩:=bounded_sequence small;exact ⟨B,b,fun n=>e (i n)⟩
    · exact ⟨δ,pδ,fun n=>hN (i n) (Nat.le_add_left N n)⟩

end
end Ericksen.Plane.Dilation
