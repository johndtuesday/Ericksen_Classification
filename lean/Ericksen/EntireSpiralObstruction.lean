import Ericksen.PolarTargetCylinder
import Ericksen.AxialBracketTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- A local rotating-block formula that is analytic off its physical axis and
continuous at one axis point forces an isotropic horizontal block. -/
theorem polar_axis_isotropy (T : V→Mat) (g : Motion) (M : Mat) (q : V) (pq : 0<q 0) (height : ℝ)
    (sym : M 1 0=M 0 1)
    (an : ∀ p : V,0<p 0 → ∀ i j,AnalyticAt ℝ (fun x=>T x i j) (g.act (F3.source p)))
    (atAxis : ∀ i j,ContinuousAt (fun x=>T x i j) (g.act (cyl 0 0 height)))
    (localEq : ∀ᶠ p in 𝓝 q,T (g.act (F3.source p))=BlockStress.conjugate (posedPolarFrame g (p 1)) M) :
    M 0 0=M 1 1 ∧ M 0 1=0 := by
  apply polar_quarter_turn g M sym
  ext i j
  have eq:=polar_axis_reading_constant g (fun x=>T x i j) (fun θ=>BlockStress.conjugate (posedPolarFrame g θ) M i j)
    q pq height (fun p hp=>an p hp i j) (fun p=>posed_block_analytic g M p i j) (atAxis i j)
    (localEq.mono fun p hp=>congrArg (fun B : Mat=>B i j) hp)
  exact (eq 0).symm.trans (eq (Real.pi/2))

/-- Neither Gram matrix of a nonaffine marked F5 shear block has a scalar
horizontal block. Both statements include the pure angular-frequency case K=0. -/
theorem nonaffine_spiral_blocks {c : Chart} {u v : V} (m : AlignedCylinder c u v) :
    let L:=logShearBlock m.A m.M m.K m.E
    (¬((L.transpose*L) 0 0=(L.transpose*L) 1 1 ∧ (L.transpose*L) 0 1=0)) ∧
    (¬((L*L.transpose) 0 0=(L*L.transpose) 1 1 ∧ (L*L.transpose) 0 1=0)) := by
  intro L
  have nzA:=m.positive.ne'
  have nzM : m.M≠0:=by intro h;have z:=m.volume;rw [h,mul_zero,zero_mul] at z;norm_num at z
  constructor <;> rintro ⟨dia,off⟩ <;> simp [L,logShearBlock,Matrix.mul_apply,Fin.sum_univ_three,mul_eq_zero,nzA,nzM] at dia off
  all_goals
    have k : m.K=0:=by tauto
    rw [k] at dia
    have mag : m.M^2=1:=by
      apply (mul_left_cancel₀ (mul_ne_zero nzA nzA) : ∀ {b c : ℝ},m.A*m.A*b=m.A*m.A*c → b=c)
      nlinarith only [dia]
    exact m.nonaffine.elim (fun h=>h k) (fun h=>h mag)

/-- The physical material strain of a nonaffine translation cylinder has no
entire analytic Cartesian extension agreeing at its marked germ. -/
theorem marked_source_strain_no_entire {c : Chart} {u v : V} (m : AlignedCylinder c u v) (T : V→Mat)
    (an : ∀ x i j,AnalyticAt ℝ (fun z=>T z i j) x) :
    ¬(T =ᶠ[𝓝 c.base.coords] pullMetric (placed c)) := by
  intro ag
  have pull:=(bracket_polar_analytic m.g m.o).continuousAt.eventually (by
    change _∈𝓝 (m.g.act (F3.source m.o));rw [show m.g.act (F3.source m.o)=_ from m.mark];exact ag)
  let L:=logShearBlock m.A m.M m.K m.E
  apply (nonaffine_spiral_blocks m).1
  apply polar_axis_isotropy T m.g (L.transpose*L) m.o m.regular 0 (congrArg (fun B : Mat=>B 0 1) (show (L.transpose*L).transpose=L.transpose*L by simp)) (fun p _ i j=>an _ i j) (fun i j=>(an _ i j).continuousAt)
  filter_upwards [pull,cylinder_strain_angle m.toMarkedCylinder] with p h eq;exact h.trans eq

/-- The spatial relative tensor of the same physical cylinder likewise cannot
extend analytically to all of Cartesian space. No inverse placement on all space
is needed for the obstruction. -/
theorem marked_spatial_strain_no_entire {c : Chart} {u v : V} (m : AlignedCylinder c u v) (T : V→Mat)
    (an : ∀ x i j,AnalyticAt ℝ (fun z=>T z i j) x) :
    ¬(T =ᶠ[𝓝 (placed c c.base.coords)] spatialB c) := by
  intro ag
  let p:=targetSpiralLabel m.toMarkedCylinder m.o
  let L:=logShearBlock m.A m.M m.K m.E
  have atMark : m.h.act (F3.source p)=placed c c.base.coords:=by rw [←m.mark];exact m.row.self_of_nhds.symm
  have pull:=(bracket_polar_analytic m.h p).continuousAt.eventually (by
    change _∈𝓝 (m.h.act (F3.source p));rw [atMark];exact ag)
  apply (nonaffine_spiral_blocks m).2
  apply polar_axis_isotropy T m.h (L*L.transpose) p (mul_pos m.positive m.regular) 0 (congrArg (fun B : Mat=>B 0 1) (show (L*L.transpose).transpose=L*L.transpose by simp)) (fun p _ i j=>an _ i j) (fun i j=>(an _ i j).continuousAt)
  filter_upwards [pull,target_cylinder_strain_angle m.toMarkedCylinder] with z h eq;exact h.trans eq

/-- A normalized translation tangent produced by the compact ruler theorem on
a fixed box has a spatial strain germ at its center incompatible with every
entire analytic tensor. This applies in the source ruler when taking reciprocal frames. -/
theorem polar_zoom_strain_no_entire {d : V} {box g s t} (Q : AnalyticTranslationTangent (d:=d) box g s t)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) (T : V→Mat)
    (an : ∀ x i j,AnalyticAt ℝ (fun z=>T z i j) x) :
    ¬(T =ᶠ[𝓝 (0:V)] stateStrain d ∘ rayEndpoint box.flow Q.base) := by
  intro eq
  obtain ⟨f,⟨m⟩⟩:=analytic_aligned_cylinder Q pos inj nz _ (mem_ball_self box.flow.time_pos)
  apply marked_spatial_strain_no_entire m T an
  rw [show placed f.frame.chart f.frame.chart.base.coords=0 from f.marked]
  filter_upwards [eq,show f.frame.chart.target∈𝓝 (0:V) from f.frame.chart.openTarget.mem_nhds (Eq.mp (congrArg (fun z : V=>z∈f.frame.chart.target) f.marked) (f.frame.chart.mapsTo _ f.frame.chart.hasBase))] with y hy hm
  exact hy.trans (f.strain _ hm).symm

end
end Ericksen.Plane.Dilation
