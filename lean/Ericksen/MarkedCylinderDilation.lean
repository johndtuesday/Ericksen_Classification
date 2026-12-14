import Ericksen.RadialStrainGerms

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility Meridian

/-- A Euclidean dilation by ρ centered at a specified Cartesian point. -/
def dilationAbout (a : V) (ρ : ℝ) (x : V) := a+ρ • (x-a)

theorem pose_dilation_about (g : Motion) (a x : V) (ρ : ℝ) :
    g.act (dilationAbout a ρ x)=dilationAbout (g.act a) ρ (g.act x) := by
  simp [dilationAbout,Motion.act,mulVec_add,mulVec_sub,mulVec_smul] <;> abel

/-- In a regular cylinder parameter chart, the full material Gram matrix
depends only on the polar angle, including arbitrary orientations of the two poses. -/
theorem cylinder_strain_angle {c : Chart} (m : MarkedCylinder c) :
    let L := logShearBlock m.A m.M m.K m.E
    ∀ᶠ q in 𝓝 m.o,pullMetric (placed c) (m.g.act (F3.source q))=
      BlockStress.conjugate (posedPolarFrame m.g (q 1)) (L.transpose*L) := by
  intro L
  let src := m.g.act ∘ F3.source
  have ct : ContinuousAt src m.o := (m.g.act_deriv _).continuousAt.comp (F3.source_smooth _).continuousAt
  have mem : ∀ᶠ q in 𝓝 m.o,src q∈c.source := ct.eventually (by change c.source∈𝓝 (m.g.act (cyl _ _ _)); rw [m.mark]; exact c.openSource.mem_nhds c.hasBase)
  filter_upwards [marked_cylinder_gradient m,mem] with q grad hq
  let S := posedPolarFrame m.g (q 1)
  let T := posedPolarFrame m.h (m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R)
  have df : DifferentiableAt ℝ (placed c) (src q) := (c.smooth.contDiffAt (c.openSource.mem_nhds hq)).differentiableAt (by simp)
  change pullMetric (placed c) (src q)=BlockStress.conjugate S (L.transpose*L)
  rw [pullMetric,chartJac_eq df,show jac (placed c) (src q)=T*L*S.transpose from grad]
  simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ←Matrix.mul_assoc T.transpose T,posed_polar_frame_orthogonal,one_mul,T]

set_option maxHeartbeats 1000000 in
/-- Dilation about any point on the source axis preserves the Cartesian strain
as a germ, with ρ allowed to vary on both sides of one. -/
theorem cylinder_strain_dilation {c : Chart} (m : MarkedCylinder c) (h : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝 1,∀ᶠ x in 𝓝 c.base.coords,
      pullMetric (placed c) (dilationAbout (m.g.act ![0,0,h]) ρ x)=pullMetric (placed c) x := by
  let P := fun (ρ : ℝ) (q : V) => (![ρ*q 0,q 1,h+ρ*(q 2-h)] : V)
  have ct (ρ) : Continuous (P ρ) := continuous_pi fun i => by fin_cases i <;> dsimp [P] <;> fun_prop
  have cp : Continuous (fun ρ => P ρ m.o) := continuous_pi fun i => by fin_cases i <;> dsimp [P] <;> fun_prop
  have mark : P 1 m.o=m.o := by ext i; fin_cases i <;> simp [P]
  have changePoint (ρ q) : dilationAbout (m.g.act ![0,0,h]) ρ (m.g.act (F3.source q))=m.g.act (F3.source (P ρ q)) := by
    rw [←pose_dilation_about]
    congr 1
    ext i; fin_cases i <;> simp [P,dilationAbout,F3.source,cyl] <;> ring
  have back : map (m.g.act ∘ F3.source) (𝓝 m.o)=𝓝 c.base.coords := by
    rw [←Filter.map_map,F3.source_map_nhds _ m.regular,m.g.map_act]
    exact congrArg nhds m.mark
  have gram := cylinder_strain_angle m
  filter_upwards [(cp.tendsto' _ _ mark).eventually (eventually_eventually_nhds.mpr gram)] with ρ near
  rw [←back]
  change ∀ᶠ q in 𝓝 m.o,pullMetric (placed c) (dilationAbout _ ρ (m.g.act (F3.source q)))=_
  filter_upwards [gram,(ct ρ).continuousAt.eventually near] with q g₀ g₁
  rw [changePoint,g₁]
  exact g₀.symm

end
end Ericksen.Plane.CylinderModes
