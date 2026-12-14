import Ericksen.PhysicalNullPencil
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
open Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Negative squared length of the horizontal lapse differential for the
unit weights of the ordinary spatial metric, in principal labels. -/
def nullLapseEnergy (L : Fin 3 → V → ℝ) (i j : Fin 3) (y : V) :=
  -((netLapseForm L 1 i y)^2+(netLapseForm L 1 j y)^2)

/-- Metric lowering on the vertical null column eliminates the signed pole
gap and leaves the negative ordinary squared component of the lapse gradient. -/
theorem null_vertical_energy_term {s H v b e : ℝ} (ns : s≠0) (nh : H≠0)
    (lower : H^2/s*v=b) (frame : b=H*e) : -s⁻¹*(H^2/s)*v*v= -e^2 := by
  have key : H*v=s*e := by
    field_simp [ns] at lower
    rw [frame] at lower
    apply mul_left_cancel₀ nh
    linear_combination lower
  field_simp [ns]
  linear_combination (H*v+s*e)*key

/-- U measured by varying the pencil is the physical negative squared
lapse-gradient length pulled to the very same developed point. -/
theorem null_vertical_energy {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (ch : isMovingMiddlePoleChart L t p Z K) (n₀ : t 0≠0) (n₂ : t 2≠0) :
    (nullPencilVariation L t K 2 2) ∘ K =ᶠ[𝓝 p] nullLapseEnergy L 0 2 := by
  filter_upwards [ch.2.2.1.continuousAt.tendsto.eventually (null_inverse_pairings ch),
    K.open_source.mem_nhds ch.2.1] with y pair inside
  have term (i : Fin 3) (hi : i≠1) (nz : t i≠0) := null_vertical_energy_term nz
    (Real.exp_ne_zero (L i y)) (by simpa only [poleLeafWeight,K.left_inv inside] using (pair.1 i hi).2)
    (net_pd_from_frame L i (netLapse L 1) y)
  change nullDiagonalReading L t K _ _ 2 2 (K y)=_
  simp only [nullDiagonalReading,poleLeafWeight,K.left_inv inside,nullLapseEnergy]
  dsimp only [netLapseForm,netLapse] at *
  linarith only [term 0 (by decide) n₀,term 2 (by decide) n₂]

/-- Differentiating the ordinary squared length contracts the unit-weight
leaf Hessian with the lapse differential; both connection contributions cancel. -/
theorem null_energy_gradient {L : Fin 3 → V → ℝ} {y : V} {i j : Fin 3}
    (ij : i≠j) (ni : (1:Fin 3)≠i) (nj : (1:Fin 3)≠j)
    (reg : ∀ k,ContDiffAt ℝ ∞ (L k) y)
    (cross : netLeafHessian L (fun _=>1) 1 i j y=0) :
    pd i (nullLapseEnergy L i j) y= -2*netLeafHessian L (fun _=>1) 1 i i y*pd i (netLapse L 1) y := by
  let a:=netLapseForm L 1 i;let b:=netLapseForm L 1 j
  have nz : ∀ k : Fin 3,k≠1 → (1:ℝ)≠0 := fun _ _=>one_ne_zero
  simp [netLeafHessian,net_sum_three_labels ij ni nj,net_leaf_gamma_eq nz,netLeg,netSlope,
    ni,ni.symm,nj,nj.symm,ij,ij.symm,net_log_offdiag] at cross
  have eq : netLeafHessian L (fun _=>1) 1 i i y=netD L i a y+netD L j (L i) y*b y := by
    simp [netLeafHessian,net_sum_three_labels ij ni nj,net_leaf_gamma_eq nz,netLeg,netSlope,
      ni,ni.symm,nj,nj.symm,ij,ij.symm,net_log_offdiag,a,b,netLapseForm]
  have da := (net_lapse_form_smooth reg 1 i).differentiableAt (by decide)
  have db := (net_lapse_form_smooth reg 1 j).differentiableAt (by decide)
  have fd := ((da.hasFDerivAt.mul da.hasFDerivAt).add (db.hasFDerivAt.mul db.hasFDerivAt)).neg
  have deriv : netD L i (nullLapseEnergy L i j) y= -(2*a y*netD L i a y+2*b y*netD L i b y) := by
    unfold netD along nullLapseEnergy;simp only [pow_two];rw [fd.fderiv]
    change -(a y*netD L i a y+a y*netD L i a y+(b y*netD L i b y+b y*netD L i b y))=
      -(2*a y*netD L i a y+2*b y*netD L i b y)
    ring
  rw [net_pd_from_frame L i,deriv,eq,net_pd_from_frame L i (netLapse L 1)]
  dsimp only [a,b,netLapseForm] at *
  linear_combination -2*netLapse L i y*netD L j (netLapse L 1) y*cross

/-- Unit weights in the physical normal equation (P) give the material
derivative of U for both principal labels, with the squared shape term. -/
theorem physical_null_energy_evolution {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i : Fin 3,i≠1 →
      pd i (nullLapseEnergy L 0 2) y=2*(pd 1 (netShapeRate L 1 i) y+
        netLapse L 1 y*(netShapeRate L 1 i y)^2)*pd i (netLapse L 1) y := by
  filter_upwards [physical_net_pole_equations pos net,net.2.2.2] with y eq reg
  have row (i j : Fin 3) (ij : i≠j) (ni : (1:Fin 3)≠i) (nj : (1:Fin 3)≠j) :
      pd i (nullLapseEnergy L i j) y=2*(pd 1 (netShapeRate L 1 i) y+netLapse L 1 y*(netShapeRate L 1 i y)^2)*pd i (netLapse L 1) y := by
    have h:=eq 1 i j ij ni nj 1 0 (by simp)
    have h' := h.2.2
    simp only [zero_mul,add_zero,one_mul,neg_one_mul] at h'
    rw [null_energy_gradient ij ni nj reg.1 h'.2,h'.1]
    ring
  intro i hi
  fin_cases i
  · exact row 0 2 (by decide) (by decide) (by decide)
  · exact (hi rfl).elim
  · have flip : nullLapseEnergy L 0 2=nullLapseEnergy L 2 0 := by funext z;simp [nullLapseEnergy,add_comm]
    rw [flip];exact row 2 0 (by decide) (by decide) (by decide)

end
end Ericksen.OneTwist
