import Ericksen.CylinderBlockIdentity
import Ericksen.MeridianJetCylinder

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- The material or spatial polar frame after applying the corresponding
orthogonal rigid motion, with either orientation. -/
def posedPolarFrame (g : Motion) (θ : ℝ) : Mat := g.Q*F3.rotation θ

theorem posed_polar_frame_orthogonal (g : Motion) (θ : ℝ) :
    (posedPolarFrame g θ).transpose*posedPolarFrame g θ=1 := by
  simp only [posedPolarFrame,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc g.Q.transpose,
    g.orthogonal,one_mul,F3.rotation_transpose_mul]

/-- On the actual marked parameter germ the Jacobian factors through the
constant shear block, with the original independent source and target poses. -/
theorem marked_cylinder_gradient {c : Chart} (m : MarkedCylinder c) :
    ∀ᶠ q in 𝓝 m.o,
      let x := m.g.act (F3.source q)
      let θ := m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R
      jac (placed c) x = posedPolarFrame m.h θ * logShearBlock m.A m.M m.K m.E *
        (posedPolarFrame m.g (q 1)).transpose := by
  let f := placed c
  let v := m.h.undo ∘ f ∘ m.g.act
  let δ := -(m.K*Real.log m.R)
  have pos : ∀ᶠ q in 𝓝 m.o, 0 < q 0 := (continuous_apply (0 : Fin 3)).continuousAt.eventually (lt_mem_nhds m.regular)
  have row : v ∘ F3.source =ᶠ[𝓝 m.o] cylinderProfile m.A m.M m.K m.E δ (fun _ => 0) := by
    filter_upwards [m.row,pos] with q eq hq
    change m.h.undo (placed c (m.g.act (cyl (q 0) (q 1) (q 2)))) = _
    rw [eq,m.h.undo_act]
    simp only [cylinderProfile,δ,Real.log_div hq.ne' m.radius.ne',add_zero,mul_sub]
    ring
  have ct : ContinuousAt (m.g.act ∘ F3.source) m.o :=
    (m.g.act_deriv _).continuousAt.comp (F3.source_smooth _).continuousAt
  have src : ∀ᶠ q in 𝓝 m.o, m.g.act (F3.source q) ∈ c.source := ct.eventually (by change c.source ∈ 𝓝 (m.g.act (cyl _ _ _)); rw [m.mark]; exact c.openSource.mem_nhds c.hasBase)
  filter_upwards [row.eventuallyEq_nhds,pos,src] with q eq hq hc
  let x := m.g.act (F3.source q)
  have df : DifferentiableAt ℝ f x := (c.smooth.contDiffAt (c.openSource.mem_nhds hc)).differentiableAt (by simp)
  have dg := (m.g.act_deriv (F3.source q)).differentiableAt
  have dh := (m.h.undo_deriv (f x)).differentiableAt
  have composed : DifferentiableAt ℝ v (F3.source q) := dh.comp (F3.source q) (df.comp (F3.source q) dg)
  have j := log_shear_cartesian_gradient (f := v) hq composed eq
  change jac (m.h.undo ∘ f ∘ m.g.act) (F3.source q)=_ at j
  rw [jac_comp m.h.undo (f ∘ m.g.act) (F3.source q) dh (df.comp (F3.source q) dg),m.h.jac_undo,jac_comp f m.g.act (F3.source q) df dg,m.g.jac_act] at j
  have cancel := congrArg (fun B : Mat => m.h.Q * B * m.g.Q.transpose) j
  dsimp only at cancel
  simp only [←Matrix.mul_assoc,mul_eq_one_comm.mp m.h.orthogonal,one_mul] at cancel
  rw [Matrix.mul_assoc _ m.g.Q,mul_eq_one_comm.mp m.g.orthogonal,mul_one] at cancel
  simpa only [posedPolarFrame,transpose_mul,Matrix.mul_assoc,δ,sub_eq_add_neg] using cancel

/-- The material adjugate pencil is one fixed Cartesian tensor on a whole
spatial neighborhood of the source mark. -/
theorem marked_cylinder_constant_pencil {c : Chart} (m : MarkedCylinder c) :
    (fun x => (pullMetric (placed c) x).adjugate + m.E^2 • pullMetric (placed c) x) =ᶠ[𝓝 c.base.coords]
      fun _ => BlockStress.conjugate m.g.Q (cylinderResonanceTensor m.A m.M m.K m.E) := by
  let src := m.g.act ∘ F3.source
  have mp : map src (𝓝 m.o) = 𝓝 c.base.coords := by
    change Filter.map (m.g.act ∘ F3.source) _ = _
    rw [←Filter.map_map,F3.source_map_nhds _ m.regular,m.g.map_act]
    exact congrArg nhds m.mark
  rw [←mp]
  change ∀ᶠ q in 𝓝 m.o, (pullMetric (placed c) (src q)).adjugate + m.E^2 • pullMetric (placed c) (src q) = _
  have mem : ∀ᶠ q in 𝓝 m.o, src q ∈ c.source := by
    change c.source ∈ Filter.map src (𝓝 m.o); rw [mp]; exact c.openSource.mem_nhds c.hasBase
  filter_upwards [marked_cylinder_gradient m,mem] with q grad hq
  let S := posedPolarFrame m.g (q 1)
  let θ := m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R
  let T := posedPolarFrame m.h θ
  let L := logShearBlock m.A m.M m.K m.E
  have df : DifferentiableAt ℝ (placed c) (src q) :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hq)).differentiableAt (by simp)
  have gram : pullMetric (placed c) (src q) = BlockStress.conjugate S (L.transpose*L) := by
    rw [pullMetric,chartJac_eq df,show jac (placed c) (src q)=T*L*S.transpose from grad]
    simp only [BlockStress.conjugate,transpose_mul,transpose_transpose,Matrix.mul_assoc,
      ←Matrix.mul_assoc T.transpose T,posed_polar_frame_orthogonal,one_mul,T]
  change (pullMetric (placed c) (src q)).adjugate + m.E^2 • _ = _
  rw [gram,adjugate_pencil_conjugate S _ (posed_polar_frame_orthogonal _ _),cylinder_block_adjugate_identity]
  change BlockStress.conjugate (m.g.Q*F3.rotation (q 1)) _ = _
  have comp (A B C : Mat) : BlockStress.conjugate (A*B) C =
      BlockStress.conjugate A (BlockStress.conjugate B C) := by simp only [BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  rw [comp,cylinder_tensor_rotation_fixed]

/-- At every spectral parameter the moving spatial frame gives the same
characteristic determinant as the based principal frame. -/
theorem marked_cylinder_spatial_pencil {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart) (μ : ℝ) :
    let L := logShearBlock m.A m.M m.K m.E
    (∏ j, (d j-μ)) = (L*L.transpose-μ • (1:Mat)).det := by
  dsimp only
  let x := f.chart.base.coords
  have grad := (marked_cylinder_gradient m).self_of_nhds
  change jac (placed f.chart) (m.g.act (F3.source m.o)) = _ at grad
  rw [show m.g.act (F3.source m.o)=x from m.mark] at grad
  have spatial : spatialB f.chart f.point = jac (placed f.chart) x * (jac (placed f.chart) x).transpose := by
    change (let J := gradient f.chart.place (f.chart.inverse (f.chart.place f.chart.base)).coords; J*J.transpose)=_
    rw [f.chart.leftInv _ f.chart.hasBase]; rfl
  have fr := f.frame.self_of_nhds
  rw [←frame_pencil_det _ _ fr.2.1,←fr.2.2.1]
  change (spatialB f.chart f.point - μ • (1:Mat)).det=_
  rw [spatial,grad,BlockStress.gram_right _ _ (posed_polar_frame_orthogonal _ _),BlockStress.gram_left,
    conjugate_pencil_det _ _ (posed_polar_frame_orthogonal _ _)]

/-- The squared axial scale of the posed cylinder occurs in the actual
spatial principal spectrum of its based chart. -/
theorem marked_cylinder_axial_stretch {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart) :
    ∃ i, d i=m.E^2 := by
  have root := (marked_cylinder_spatial_pencil f m (m.E^2)).trans (cylinder_axial_pencil_root _ _ _ _)
  obtain ⟨j,_,h⟩ := Finset.prod_eq_zero_iff.mp root
  exact ⟨j,sub_eq_zero.mp h⟩

end
end Ericksen.Plane
