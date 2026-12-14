import Ericksen.PrincipalImmersionNet
import Ericksen.PrincipalShapeSeeds

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- For a nonzero vector in the kernel of a row on the parameter plane,
the rotated coefficient row is a multiple of that vector. The result
requires no continuous choice of kernel vectors. -/
theorem principal_row_kernel (L : P→L[ℝ]ℝ) (w : P) (nz : w≠0) (eq : L w=0) :
    ∃ c : ℝ,(![-L (basisVector 1),L (basisVector 0)] : P)=c • w := by
  have dec : w=w 0 • basisVector 0+w 1 • basisVector 1 := by
    ext i;fin_cases i <;> simp [basisVector]
  rw [dec,map_add,map_smul,map_smul] at eq
  change w 0 * L (basisVector 0)+w 1 * L (basisVector 1)=0 at eq
  by_cases h : w 0=0
  · have n : w 1≠0 := fun zero=>nz (by ext i;fin_cases i;exact h;exact zero)
    have van : L (basisVector 1)=0 := (mul_eq_zero.mp (by simpa [h] using eq)).resolve_left n
    refine ⟨L (basisVector 0)/w 1,?_⟩
    ext i;fin_cases i <;> simp [h,van,n,div_mul_cancel₀]
  · refine ⟨-L (basisVector 1)/w 0,?_⟩
    ext i;fin_cases i <;> simp [h,div_mul_cancel₀]
    field_simp;linarith

/-- Smoothly realize a simple principal line on the original parameter
plane. An arbitrary pointwise choice of unit tangent lifts is sufficient.
The row of the normal-derivative defect is required to be nonzero only at
the mark. Locally the new ambient tangent has unit length. -/
theorem smooth_surface_principal_line {X N : P→V} {z : P} {k : ℝ} (v : P→P)
    (sx : ContDiffAt ℝ ∞ X z) (sn : ContDiffAt ℝ ∞ N z)
    (live : ∃ t : P,(fderiv ℝ N z+k • fderiv ℝ X z) t≠0)
    (obs : ∀ᶠ y in 𝓝 z,dot (fderiv ℝ X y (v y)) (fderiv ℝ X y (v y))=1 ∧
      fderiv ℝ N y (v y)=(-k) • fderiv ℝ X y (v y)) :
    ∃ u : P→P,ContDiffAt ℝ ∞ u z ∧ ∀ᶠ y in 𝓝 z,
      dot (fderiv ℝ X y (u y)) (fderiv ℝ X y (u y))=1 ∧ ∃ c : ℝ,u y=c • v y := by
  let D (y : P) := fderiv ℝ X y
  let E (y : P) := fderiv ℝ N y+k • D y
  obtain ⟨t,nt⟩:=live
  let b:=E z t
  have non : b≠0 := nt
  let L (y : P) := (axisForm b).comp (E y)
  let raw (y : P) : P := ![-L y (basisVector 1),L y (basisVector 0)]
  have sd : ContDiffAt ℝ ∞ D z := sx.fderiv_right (by simp)
  have se : ContDiffAt ℝ ∞ E z := (sn.fderiv_right (by simp)).add (contDiffAt_const.smul sd)
  have sr : ContDiffAt ℝ ∞ raw z := by
    apply contDiffAt_pi.mpr;intro i;fin_cases i
    · exact ((axisForm b).contDiff.contDiffAt.comp z (se.clm_apply contDiffAt_const)).neg
    · exact (axisForm b).contDiff.contDiffAt.comp z (se.clm_apply contDiffAt_const)
  have mr : ∀ᶠ y in 𝓝 z,∃ c : ℝ,raw y=c • v y := by
    filter_upwards [obs] with y hy
    have nz : v y≠0 := by intro vv;have bad:=hy.1;rw [vv,map_zero] at bad;simp [dot] at bad
    apply principal_row_kernel (L y) (v y) nz
    change axisForm b (fderiv ℝ N y (v y)+k • D y (v y))=0
    rw [hy.2,show (-k) • fderiv ℝ X y (v y)=-(k • D y (v y)) by rw [neg_smul],neg_add_cancel,map_zero]
  have nz : raw z≠0 := by
    intro hh
    have l0 : L z (basisVector 0)=0 := congrFun hh 1
    have l1 : L z (basisVector 1)=0 := neg_eq_zero.mp (congrFun hh 0)
    have dec : t=t 0 • basisVector 0+t 1 • basisVector 1 := by ext i;fin_cases i <;> simp [basisVector]
    have dead : L z t=0 := by
      conv_lhs => arg 2;rw [dec]
      rw [map_add,map_smul,map_smul,l0,l1,smul_zero,smul_zero,add_zero]
    exact non (dotProduct_self_eq_zero.mp ((axisForm_apply b b).symm.trans dead))
  let F (y : P):=D y (raw y)
  have sf : ContDiffAt ℝ ∞ F z := sd.clm_apply sr
  have nonF : F z≠0 := by
    obtain ⟨c,hc⟩:=mr.self_of_nhds
    have cn : c≠0 := fun cc=>nz (by simpa [cc] using hc)
    have vn : D z (v z)≠0 := by intro vv;have bad:=obs.self_of_nhds.1;change dot (D z (v z)) (D z (v z))=1 at bad;rw [vv] at bad;simp [dot] at bad
    change D z (raw z)≠0;rw [hc,map_smul];exact smul_ne_zero cn vn
  let h (y : P):=dot (F y) (F y)
  have sh : ContDiffAt ℝ ∞ h z := (lower.contDiff.contDiffAt.comp z sf).clm_apply sf
  have pos : 0<h z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>nonF (dotProduct_self_eq_zero.mp eq.symm))
  let scale (y : P) := (Real.sqrt (h y))⁻¹
  have ss : ContDiffAt ℝ ∞ scale z := (sh.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne'
  refine ⟨fun y=>scale y • raw y,ss.smul sr,?_⟩
  filter_upwards [sh.continuousAt.eventually (Ioi_mem_nhds pos),mr] with y hy hyc
  obtain ⟨c,hc⟩:=hyc
  refine ⟨?_,scale y*c,by rw [hc,smul_smul]⟩
  rw [map_smul]
  change dotProduct (_ • _) (_ • _)=1
  rw [smul_dotProduct,dotProduct_smul]
  change (Real.sqrt (h y))⁻¹*((Real.sqrt (h y))⁻¹*h y)=1
  have hp : 0<h y := hy
  rw [←Real.sq_sqrt hp.le];field_simp [(Real.sqrt_pos.mpr hp).ne']

end
end Ericksen.Variable
