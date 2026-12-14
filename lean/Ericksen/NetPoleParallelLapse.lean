import Ericksen.NetPoleSpectralData
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Frame components of the measured leaf lapse covector. -/
def netLapseForm (L : Fin 3 → V → ℝ) (n i : Fin 3) := netD L i (netLapse L n)

/-- The signed square of the leaf lapse gradient in the physical frame. -/
def netLapseNorm (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (y : V) : ℝ :=
  t i*(netLapseForm L n i y)^2+t j*(netLapseForm L n j y)^2

/-- Smoothness of a frame component of the lapse differential. -/
theorem net_lapse_form_smooth {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ k,ContDiffAt ℝ ∞ (L k) y)
    (n i : Fin 3) : ContDiffAt ℝ ∞ (netLapseForm L n i) y := by
  unfold netLapseForm; simp_rw [funext (netD_eq L i (netLapse L n))]
  exact (reg i).neg.exp.mul (pd_smooth (reg n).exp i)

/-- Leibniz's rule in the physical unit frame. -/
theorem net_frame_product {L : Fin 3 → V → ℝ} {y : V} (i : Fin 3) {a b : V → ℝ}
    (da : DifferentiableAt ℝ a y) (db : DifferentiableAt ℝ b y) :
    netD L i (fun z=>a z*b z) y = a y*netD L i b y+b y*netD L i a y := by
  unfold netD along; rw [(da.hasFDerivAt.mul db.hasFDerivAt).fderiv]; rfl

/-- The parallel lapse covector equations on a horizontal ordered pair,
with diagonal and mixed entries read directly from its two vanishing Hessians. -/
theorem net_pole_parallel_rates {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (diag : netLeafHessian L t n i i y=0) (cross : netLeafHessian L t n i j y=0) :
    netD L i (netLapseForm L n i) y= -(t j/t i)*netD L j (L i) y*netLapseForm L n j y ∧
    netD L i (netLapseForm L n j) y= netD L j (L i) y*netLapseForm L n i y := by
  simp [netLeafHessian,net_sum_three_labels ij ni nj,net_leaf_gamma_eq nz,netLeg,netSlope,
    ni,ni.symm,nj,nj.symm,ij,ij.symm,net_log_offdiag] at diag cross
  unfold netLapseForm; exact ⟨by linear_combination diag,by linear_combination cross⟩

/-- Both tangential coordinate derivatives of the signed square are zero for
a parallel lapse covector. The statement for the first direction can be reused
in reversed label order and requires no nonnull assumption. -/
theorem net_lapse_norm_stationary {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) (reg : ∀ k,ContDiffAt ℝ ∞ (L k) y)
    (diag : netLeafHessian L t n i i y=0) (cross : netLeafHessian L t n i j y=0) :
    pd i (netLapseNorm L t n i j) y=0 := by
  obtain ⟨p,q⟩ := net_pole_parallel_rates ij ni nj nz diag cross
  have da := (net_lapse_form_smooth reg n i).differentiableAt (by decide)
  have db := (net_lapse_form_smooth reg n j).differentiableAt (by decide)
  have df := ((da.hasFDerivAt.mul da.hasFDerivAt).const_mul (t i)).add ((db.hasFDerivAt.mul db.hasFDerivAt).const_mul (t j))
  rw [net_pd_from_frame L i]
  change _*fderiv ℝ (fun z=>t i*(netLapseForm L n i z)^2+t j*(netLapseForm L n j z)^2) y (netFrameField L i y)=_
  simp only [pow_two]
  rw [df.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _*(t i*(_*netD L i (netLapseForm L n i) y+_*netD L i (netLapseForm L n i) y)+t j*(_*netD L i (netLapseForm L n j) y+_*netD L i (netLapseForm L n j) y))=0
  rw [p,q]; field_simp [nz i ni.symm]; ring

/-- The physical covector complementary to dL has coordinate components
−tⱼ(EⱼL)Hᵢ and tᵢ(EᵢL)Hⱼ. Their cross derivatives agree when the two diagonal
Hessian entries vanish. This is the integrability needed for nonnull development. -/
theorem net_lapse_companion_closed {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {y : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) (reg : ∀ k,ContDiffAt ℝ ∞ (L k) y)
    (h : ∀ r s : Fin 2,netLeafHessian L t n (![i,j] r) (![i,j] s) y=0) :
    pd i (fun z=>t i*(netLapseForm L n i z*netLapse L j z)) y =
    pd j (fun z=> -t j*(netLapseForm L n j z*netLapse L i z)) y := by
  have p := (net_pole_parallel_rates ij ni nj nz (h 0 0) (h 0 1)).1
  have q := (net_pole_parallel_rates ij.symm nj ni nz (h 1 1) (h 1 0)).1
  have der (u v : Fin 3) (s : ℝ) :
      pd u (fun z=>s*(netLapseForm L n u z*netLapse L v z)) y =
      s*netLapse L u y*(netLapseForm L n u y*(netLapse L v y*netD L u (L v) y)+
        netLapse L v y*netD L u (netLapseForm L n u) y) := by
    have da := (net_lapse_form_smooth reg n u).differentiableAt (by decide)
    have db : DifferentiableAt ℝ (netLapse L v) y := (reg v).exp.differentiableAt (by decide)
    rw [show pd u (fun z=>s*(netLapseForm L n u z*netLapse L v z)) y=
      s*pd u (fun z=>netLapseForm L n u z*netLapse L v z) y from
        DFunLike.congr_fun (((da.mul db).hasFDerivAt.const_mul s).fderiv) _,
      net_pd_from_frame L u,net_frame_product u da db,net_lapse_first u v ((reg v).differentiableAt (by decide))]
    ring
  rw [der,der,p,q]; field_simp [nz i ni.symm,nz j nj.symm]; ring
end
end Ericksen.OneTwist
