import Ericksen.PairedLeafNormalDrift
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- The coordinate Levi-Civita formula on a leaf with metric
C dx² + B dy². A horizontal index 0 or 1 is chart index 1 or 2. -/
def horizontalChristoffel (C B : V → ℝ) (z : V) (i j k : Fin 2) : ℝ :=
  let g : Fin 2 → V → ℝ := ![C,B]
  ((if j=k then pd i.succ (g k) z else 0)+(if i=k then pd j.succ (g k) z else 0)-
    (if i=j then pd k.succ (g i) z else 0))/(2*g k z)

/-- Covariant Hessian of the lapse for one diagonal leaf metric,
formed with its actual coordinate derivatives. -/
def horizontalHessian (C B N : V → ℝ) (z : V) (i j : Fin 2) : ℝ :=
  pd i.succ (pd j.succ N) z-∑ k:Fin 2,horizontalChristoffel C B z i j k*pd k.succ N z

/-- A constant weight times a squared exponential length, and its
derivative along any coordinate direction. -/
theorem length_square_partial {a : V → ℝ} {z : V} (da : DifferentiableAt ℝ a z) (c : ℝ) (i : Fin 3) :
    pd i (fun y=>c*Real.exp (2*a y)) z=2*(c*Real.exp (2*a z))*pd i a z := by
  unfold pd;rw [(((da.hasFDerivAt.const_mul 2).exp).const_mul c).fderiv];simp;ring

/-- The three horizontal covariant Hessian entries divided out by the
positive lapse factor, for arbitrary positive ruler lengths and fixed
nonzero weights. The mixed entry has the same expression for either ruler. -/
theorem horizontal_lapse_hessians {u a b : V → ℝ} {z : V}
    (su : ContDiffAt ℝ 2 u z) (da : DifferentiableAt ℝ a z) (db : DifferentiableAt ℝ b z)
    {c k : ℝ} (hc : c≠0) (hk : k≠0) :
    let N:=fun y=>Real.exp (u y)
    let C:=fun y=>c*Real.exp (2*a y)
    let B:=fun y=>k*Real.exp (2*b y)
    horizontalHessian C B N z 0 0=N z*(pd 1 (pd 1 u) z+(pd 1 u z)^2-pd 1 a z*pd 1 u z+
      C z/B z*pd 2 a z*pd 2 u z) ∧
    horizontalHessian C B N z 1 1=N z*(pd 2 (pd 2 u) z+(pd 2 u z)^2-pd 2 b z*pd 2 u z+
      B z/C z*pd 1 b z*pd 1 u z) ∧
    horizontalHessian C B N z 0 1=N z*(pd 1 (pd 2 u) z+pd 1 u z*pd 2 u z-
      pd 2 a z*pd 1 u z-pd 1 b z*pd 2 u z) := by
  intro N C B
  have jet:=leaf_jet_exp su
  have first (i : Fin 3) : pd i N z=N z*pd i u z := congrArg (fun h : LeafJet=>h.grad i) jet
  have second (i j : Fin 3) : pd i (pd j N) z=N z*(pd i u z*pd j u z+pd i (pd j u) z) :=
    congrArg (fun h : LeafJet=>h.hess i j) jet
  have c' (i : Fin 3) : pd i C z=2*C z*pd i a z:=length_square_partial da c i
  have b' (i : Fin 3) : pd i B z=2*B z*pd i b z:=length_square_partial db k i
  have cn : C z≠0:=mul_ne_zero hc (Real.exp_ne_zero _)
  have bn : B z≠0:=mul_ne_zero hk (Real.exp_ne_zero _)
  simp [horizontalHessian,horizontalChristoffel,Fin.sum_univ_two,first,second,c',b']
  refine ⟨?_,?_,?_⟩ <;> field_simp [cn,bn] <;> ring
end
end Ericksen.OneTwist
