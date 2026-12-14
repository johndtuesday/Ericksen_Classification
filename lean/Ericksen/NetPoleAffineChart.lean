import Ericksen.PhysicalNetPoleEquations
import Ericksen.PhaseSystem
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

open Ericksen.Phase

/-- A parametrized leaf with parallel parameter directions. The two covectors
c give the components of dY in the physical unit frame. Their derivative equation
is the vanishing of the pulled-back connection on constant parameter vectors.
Immersion and injectivity are unnecessary for the implication below. -/
def netParallelLeafAt (L : Fin 3 → V → ℝ) (t : V) (n : Fin 3) (e : Fin 2 → Fin 3)
    (Y : P → V) (c : Fin 2 → P → P →L[ℝ] ℝ) (x : P) : Prop :=
  DifferentiableAt ℝ Y x ∧ (∀ k u,DifferentiableAt ℝ (fun z=>c k z u) x) ∧
  (∀ v,fderiv ℝ Y x v=∑ k,c k x v • netFrameField L (e k) (Y x)) ∧
  ∀ k u v,fderiv ℝ (fun z=>c k z u) x v =
    -∑ r,∑ s,c r x v*c s x u*netLeafGamma t (netBends L (Y x)) n (e r) (e s) (e k)

/-- The derivative of a scalar pulled back to the parameter plane is obtained
by measuring its two physical frame derivatives against the actual velocity. -/
theorem net_leaf_parameter_chain {L : Fin 3 → V → ℝ} {t : V} {n : Fin 3} {e : Fin 2 → Fin 3}
    {Y : P → V} {c : Fin 2 → P → P →L[ℝ] ℝ} {x : P} (chart : netParallelLeafAt L t n e Y c x)
    (q : V → ℝ) (dq : DifferentiableAt ℝ q (Y x)) (v : P) :
    fderiv ℝ (fun z=>q (Y z)) x v=∑ k,c k x v*netD L (e k) q (Y x) := by
  change fderiv ℝ (q ∘ Y) x v=_
  rw [(dq.hasFDerivAt.comp x chart.1.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,chart.2.2.1,map_sum,map_smul,smul_eq_mul]
  rfl

/-- The derivative of the pulled-back covector vanishes when the lapse Hessian
vanishes and the parameter directions are parallel. This is the connection
chain rule with both changes of frame differentiated. -/
theorem net_leaf_parameter_parallel {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) {Y : P → V} {c : Fin 2 → P → P →L[ℝ] ℝ} {x : P}
    (chart : netParallelLeafAt L t n ![i,j] Y c x) (reg : ∀ k,ContDiffAt ℝ ∞ (L k) (Y x))
    (hess : ∀ r s : Fin 2,netLeafHessian L t n (![i,j] r) (![i,j] s) (Y x)=0) (u : P) :
    let e : Fin 2 → Fin 3 := ![i,j]
    let g := fun z=>∑ k,c k z u*netD L (e k) (netLapse L n) (Y z)
    DifferentiableAt ℝ g x ∧ fderiv ℝ g x=0 := by
  intro e g
  let α := fun k=>netD L (e k) (netLapse L n)
  have da (k : Fin 2) : DifferentiableAt ℝ (α k) (Y x) := by
    change DifferentiableAt ℝ (netD L (e k) (netLapse L n)) (Y x)
    simp_rw [funext (netD_eq L (e k) (netLapse L n))]
    exact ((reg (e k)).neg.exp.mul (pd_smooth (reg n).exp (e k))).differentiableAt (by decide)
  have parallel (r s : Fin 2) : netD L (e r) (α s) (Y x) =
      ∑ k : Fin 2, netLeafGamma t (netBends L (Y x)) n (e r) (e s) (e k)*α k (Y x) := by
    have h := sub_eq_zero.mp (hess r s)
    simp only [net_sum_three_labels ij ni nj,if_neg ni.symm,if_neg nj.symm,if_pos rfl,add_zero] at h
    simpa only [Fin.sum_univ_two,if_true,add_zero] using h
  have single (k : Fin 2) := ((chart.2.1 k u).hasFDerivAt.mul ((da k).hasFDerivAt.comp x chart.1.hasFDerivAt))
  have d := (single 0).add (single 1)
  have eg : g=fun z=>c 0 z u*(α 0 (Y z))+c 1 z u*(α 1 (Y z)) := by funext z; exact Fin.sum_univ_two _
  rw [eg]
  refine ⟨d.differentiableAt,?_⟩
  simp only [Function.comp_def] at d
  rw [d.fderiv]
  ext v
  have chain (k : Fin 2) : fderiv ℝ (α k) (Y x) (fderiv ℝ Y x v) =
      ∑ r,c r x v*netD L (e r) (α k) (Y x) := by
    rw [chart.2.2.1]; simp only [map_sum,map_smul,smul_eq_mul]; rfl
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,smul_eq_mul,Function.comp_apply,chart.2.2.2,chain,parallel,Fin.sum_univ_two]
  ring

/-- On a connected open parameter patch with parallel coordinate directions,
the geometric zero Hessian implies one affine function on the whole patch.
The linear part is explicitly the physical lapse derivative at the marked parameter. -/
theorem net_pole_affine_parameters {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) {Y : P → V} {c : Fin 2 → P → P →L[ℝ] ℝ}
    {W : Set P} {o : P} (op : IsOpen W) (conn : IsPreconnected W) (mem : o∈W)
    (chart : ∀ x∈W,netParallelLeafAt L t n ![i,j] Y c x)
    (reg : ∀ x∈W,∀ k,ContDiffAt ℝ ∞ (L k) (Y x))
    (hess : ∀ x∈W,∀ r s : Fin 2,netLeafHessian L t n (![i,j] r) (![i,j] s) (Y x)=0) :
    let H:=fun x=>netLapse L n (Y x)
    ∀ x∈W,H x=H o+fderiv ℝ H o (x-o) := by
  intro H
  have dh (x) (hx : x∈W) : DifferentiableAt ℝ H x :=
    ((reg x hx n).exp.differentiableAt (by decide)).comp x (chart x hx).1
  have fixed (x) (hx : x∈W) : fderiv ℝ H x=fderiv ℝ H o := by
    ext u
    rw [net_leaf_parameter_chain (chart x hx) (netLapse L n) ((reg x hx n).exp.differentiableAt (by decide)),
      net_leaf_parameter_chain (chart o mem) (netLapse L n) ((reg o mem n).exp.differentiableAt (by decide))]
    exact op.is_const_of_fderiv_eq_zero (𝕜:=ℝ) conn
      (fun z hz=>(net_leaf_parameter_parallel ij ni nj (chart z hz) (reg z hz) (hess z hz) u).1.differentiableWithinAt)
      (fun z hz=>(net_leaf_parameter_parallel ij ni nj (chart z hz) (reg z hz) (hess z hz) u).2) hx mem
  let A:=fderiv ℝ H o
  obtain ⟨b,hb⟩ := op.exists_eq_add_of_fderiv_eq conn (f:=H) (g:=fun z=>A z)
    (fun x hx=>(dh x hx).differentiableWithinAt) A.differentiable.differentiableOn
    (fun x hx=>(fixed x hx).trans A.hasFDerivAt.fderiv.symm)
  intro x hx
  change H x=H o+A (x-o)
  rw [hb hx,hb mem,map_sub]; ring
end
end Ericksen.OneTwist
