import Ericksen.PolarSpiralAxis

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- Target cylindrical labels of the marked F5 model, in the actual target pose. -/
def targetSpiralLabel {c : Chart} (m : MarkedCylinder c) (p : V) : V :=
  ![m.A*p 0,m.M*p 1+m.K*Real.log (p 0/m.R),m.E*p 2]

/-- At positive radius, target cylindrical labels are regular local coordinates
for the marked nondegenerate model, including negative axial and angular scales. -/
theorem target_spiral_label_inverse {c : Chart} (m : MarkedCylinder c) :
    ∃ H : V→V,ContinuousAt H (targetSpiralLabel m m.o) ∧ H (targetSpiralLabel m m.o)=m.o ∧
      ∀ y,targetSpiralLabel m (H y)=y := by
  have nzM : m.M≠0:=by intro z;have h:=m.volume;rw [z,mul_zero,zero_mul] at h;norm_num at h
  have nzE : m.E≠0:=by intro z;have h:=m.volume;rw [z,mul_zero] at h;norm_num at h
  let H:=fun y : V=> ![y 0/m.A,(y 1-m.K*Real.log ((y 0/m.A)/m.R))/m.M,y 2/m.E]
  have invR (r) : m.A*r/m.A=r:=by field_simp [m.positive.ne']
  refine ⟨H,?_,?_,?_⟩
  · have px : (targetSpiralLabel m m.o 0/m.A)/m.R≠0:=by change (m.A*m.o 0/m.A)/m.R≠0;rw [invR];exact (div_pos m.regular m.radius).ne'
    have dr : ContinuousAt (fun y : V=>(y 0/m.A)/m.R) (targetSpiralLabel m m.o):=((show Continuous (fun y : V=>y 0) from continuous_apply 0).continuousAt.div_const m.A).div_const m.R
    apply continuousAt_pi.mpr;intro i;fin_cases i
    · exact (continuous_apply 0).continuousAt.div_const _
    · exact ((continuous_apply 1).continuousAt.sub (continuousAt_const.mul (dr.log px))).div_const _
    · exact (continuous_apply 2).continuousAt.div_const _
  · ext i;fin_cases i <;> simp [H,targetSpiralLabel,invR,m.positive.ne',nzM,nzE]
  · intro y;ext i;fin_cases i <;> simp [H,targetSpiralLabel,m.positive.ne',nzM,nzE] <;> field_simp [m.positive.ne',nzM,nzE]

/-- The spatial left Cauchy–Green tensor of the actual pose has constant target
cylindrical components. Its angular block is L Lᵀ; its source counterpart is Lᵀ L. -/
theorem target_cylinder_strain_angle {c : Chart} (m : MarkedCylinder c) :
    let L:=logShearBlock m.A m.M m.K m.E
    ∀ᶠ p in 𝓝 (targetSpiralLabel m m.o),spatialB c (m.h.act (F3.source p))=
      BlockStress.conjugate (posedPolarFrame m.h (p 1)) (L*L.transpose) := by
  intro L
  let src:=fun p=>m.g.act (F3.source p)
  have mem : ∀ᶠ p in 𝓝 m.o,src p∈c.source:=(bracket_polar_analytic m.g m.o).continuousAt.eventually
    (by change c.source∈𝓝 (m.g.act (F3.source m.o));rw [show m.g.act (F3.source m.o)=_ from m.mark];exact c.openSource.mem_nhds c.hasBase)
  have on : ∀ᶠ p in 𝓝 m.o,spatialB c (m.h.act (F3.source (targetSpiralLabel m p)))=
      BlockStress.conjugate (posedPolarFrame m.h (targetSpiralLabel m p 1)) (L*L.transpose):=by
    filter_upwards [mem,m.row,marked_cylinder_gradient m,(continuous_apply (0:Fin 3)).continuousAt.eventually (Ioi_mem_nhds m.regular)] with p hp row grad pr
    have sp : spatialB c (placed c (src p))=jac (placed c) (src p)*(jac (placed c) (src p)).transpose:=by
      change (let J:=gradient c.place (c.inverse (c.place ⟨src p⟩)).coords;J*J.transpose)=_
      rw [c.leftInv _ hp];rfl
    rw [show m.h.act (F3.source (targetSpiralLabel m p))=placed c (src p) from row.symm,sp]
    change jac (placed c) (src p)=_ at grad
    rw [grad,BlockStress.gram_right _ _ (posed_polar_frame_orthogonal _ _),BlockStress.gram_left]
    have log:=Real.log_div (show p 0≠0 from (show 0<p 0 from pr).ne') m.radius.ne'
    simp [targetSpiralLabel,log,mul_sub,add_sub_assoc,L]
  obtain ⟨H,ct,base,inv⟩:=target_spiral_label_inverse m
  have pulled:=ct.eventually (base.symm ▸ on)
  exact pulled.mono fun x hx=>by simpa only [inv] using hx

end
end Ericksen.Plane.Dilation
