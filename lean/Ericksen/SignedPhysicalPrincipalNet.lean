import Ericksen.NetSignEquilibrium
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open Ericksen.Plane.ScrewExterior
noncomputable section

/-- Reflect both the spatial axes and the principal column labels.
The two orientation factors cancel even for an odd sign pattern. -/
def netSignFrame {d : V} (s : Fin 3 → Bool) (f : BasedFrame d) : BasedFrame d where
  chart:=netSignChart s f.chart
  inc:=net_sign_incompressible s f.inc
  axes:=fun y=>BlockStress.conjugate (signMatrix s) (f.axes (netSignEquiv s y))
  frame:=by
    change ∀ᶠ y in 𝓝 (placed (netSignChart s f.chart) (netSignChart s f.chart).base.coords),_
    rw [net_sign_chart_mark]
    filter_upwards [(net_sign_tendsto s f.point).eventually f.frame] with y h
    let R:=netSignEquiv s
    let D:=signMatrix s
    let A:=f.axes (R y)
    have unit : BlockStress.conjugate D (1:Mat)=1 := by
      unfold BlockStress.conjugate;rw [Matrix.mul_one,show D.transpose=D from diagonal_transpose _,signMatrix_square]
    refine ⟨(net_sign_conjugate_det s A).trans h.1,?_,?_,?_⟩
    · rw [net_sign_conjugate_transpose,←net_sign_conjugate_mul,h.2.1];exact unit
    · rw [net_sign_spatial_tensor,h.2.2.1]
      change BlockStress.conjugate D ((A*diagonal d)*A.transpose)=_
      rw [net_sign_conjugate_mul,net_sign_conjugate_mul,net_sign_conjugate_diagonal,←net_sign_conjugate_transpose];rfl
    · intro a b
      simp_rw [net_sign_conjugate_entry]
      exact (contDiffAt_const.mul ((h.2.2.2 a b).comp y R.contDiff.contDiffAt)).mul contDiffAt_const

/-- The Euclidean dot product is preserved for every sign pattern. -/
theorem net_sign_dot (s : Fin 3 → Bool) (u v : V) : dot (netSignEquiv s u) (netSignEquiv s v)=dot u v := by
  unfold dot;apply Finset.sum_congr rfl;intro i _
  change netSign s i*u i*(netSign s i*v i)=_
  linear_combination (u i*v i)*net_sign_unit s i

/-- Both signed vectors give the same metric reading for arbitrary
diagonal weights and arbitrary log lengths. -/
theorem net_sign_metric (s : Fin 3 → Bool) (L : Fin 3 → V → ℝ) (w y u v : V) :
    netMetric L w y (netSignEquiv s u) (netSignEquiv s v)=netMetric L w y u v := by
  unfold netMetric;apply Finset.sum_congr rfl;intro i _
  change w i*Real.exp (2*L i y)*(netSign s i*u i)*(netSign s i*v i)=_
  linear_combination (w i*Real.exp (2*L i y)*u i*v i)*net_sign_unit s i

/-- Transport the original net, its actual inverse placement, its signed
principal frame, both metric readings, and the same volume normalization
through any simultaneous relabeling. -/
theorem physical_principal_net_sign {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (s : Fin 3 → Bool) (net : physicalPrincipalNet f F J L) :
    physicalPrincipalNet (netSignFrame s f) (netSignChart s F) (netSignChart s J) (fun i=>L i ∘ netSignEquiv s) := by
  let R:=netSignEquiv s
  refine ⟨?_,congrArg R net.2.1,?_,?_⟩
  · rw [net_sign_chart_mark,net.1];exact (net_sign_chart_mark s f.chart).symm
  · funext x
    change R (placed J (R x))=R (inverseCoord f.chart (R (R (placed F (R x)))))
    rw [net_sign_invol,net.2.2.1];rfl
  · filter_upwards [(net_sign_tendsto s F.base.coords).eventually net.2.2.2] with y h
    refine ⟨fun i=>(h.1 i).comp y R.contDiff.contDiffAt,h.2.1,?_,?_⟩
    · intro i
      change fderiv ℝ (R ∘ placed F ∘ R) y (basisVector i)=_
      rw [net_sign_derivative,net_sign_axis,map_smul,←show pd i (placed F) (R y)=fderiv ℝ (placed F) (R y) (basisVector i) from rfl,h.2.2.1]
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,principalColumn_apply]
      change netSign s j*(netSign s i*(Real.exp (L i (R y))*principalColumn f.axes i (placed F (R y)) j))=
        Real.exp (L i (R y))*BlockStress.conjugate (signMatrix s) (f.axes (R (R (placed F (R y))))) j i
      rw [net_sign_invol,net_sign_conjugate_entry,principalColumn_apply];ring
    · intro u v
      have pair (c : Chart) : Tilt.derivativeMetric (placed (netSignChart s c)) y u v=Tilt.derivativeMetric (placed c) (R y) (R u) (R v) := by
        change dot (fderiv ℝ (R ∘ placed c ∘ R) y u) (fderiv ℝ (R ∘ placed c ∘ R) y v)=_
        rw [net_sign_derivative,net_sign_derivative,net_sign_dot];rfl
      obtain ⟨hf,hj⟩:=h.2.2.2 (R u) (R v)
      exact ⟨(pair F).trans (hf.trans (net_sign_metric s L _ _ _ _)),(pair J).trans (hj.trans (net_sign_metric s L _ _ _ _))⟩
end
end Ericksen.OneTwist
