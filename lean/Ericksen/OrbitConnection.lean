import Ericksen.MeasuredJetBounds

namespace Ericksen.Phase
open Filter Set Topology Metric Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- A planar section of an actual Euclidean Killing orbit in zoom coordinates. -/
structure OrbitSection where
  generator : Generator 0
  origin : V
  scale : ℝ
  position : P → V

namespace OrbitSection
def velocity (s : OrbitSection) (x : P) := s.generator.field (s.origin+s.scale • s.position x)
def tangent (s : OrbitSection) (i : Fin 2) := dir (basisVector i) s.position
def speed (s : OrbitSection) (x : P) := dot (s.velocity x) (s.velocity x)
def mixed (s : OrbitSection) (i : Fin 2) (x : P) := dot (s.velocity x) (s.tangent i x)
def connection (s : OrbitSection) (x : P) : P := fun i => s.mixed i x / s.speed x
def gramEntry (s : OrbitSection) (i j : Fin 2) (x : P) :=
  dot (s.tangent i x) (s.tangent j x)-s.mixed i x*s.mixed j x / s.speed x
def metric (s : OrbitSection) (x : P) : Sym := ![s.gramEntry 0 0 x,s.gramEntry 0 1 x,s.gramEntry 1 1 x]

/-- Sign convention of the existing phase equations: curl is ∂₁α₀−∂₀α₁.
This coefficient has no reciprocal zoom factor. -/
def curvatureCoeff (s : OrbitSection) (x : P) :=
  let Y := s.velocity x
  let X := s.tangent 0 x
  let Z := s.tangent 1 x
  let Ω := s.generator.rotation
  (dot (Ω Z) X-dot (Ω X) Z)/s.speed x -
    (s.mixed 0 x*(2*dot Y (Ω Z))-s.mixed 1 x*(2*dot Y (Ω X)))/s.speed x^2

theorem velocity_eq (s : OrbitSection) (x : P) :
    s.velocity x=s.generator.field s.origin+s.scale • s.generator.rotation (s.position x) := by
  simp [velocity,Generator.field]; abel

private lemma dot_diff {f g : P → V} {x : P} (h : DifferentiableAt ℝ f x) (l : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => dot (f y) (g y)) x :=
  DifferentiableAt.sum (fun i _ => (differentiableAt_pi.mp h i).mul (differentiableAt_pi.mp l i))

private lemma derivative_dot {f g : P → V} {x : P} (h : DifferentiableAt ℝ f x) (l : DifferentiableAt ℝ g x) (u : P) :
    dir u (fun y => dot (f y) (g y)) x = dot (dir u f x) (g x)+dot (f x) (dir u g x) := by
  have d (a) := (differentiableAt_pi.mp h a).mul (differentiableAt_pi.mp l a)
  unfold dir dot
  rw [fderiv_sum (fun i _ => d i)]
  simp only [ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [fderiv_mul (differentiableAt_pi.mp h i) (differentiableAt_pi.mp l i),
    (hasFDerivAt_pi'.mp h.hasFDerivAt i).fderiv,(hasFDerivAt_pi'.mp l.hasFDerivAt i).fderiv]
  simp; ring

theorem connection_curvature (s : OrbitSection) {x : P} (reg : ContDiffAt ℝ 2 s.position x)
    (speed_ne : s.speed x≠0) : curl (phaseJac s.connection x)=s.scale*s.curvatureCoeff x := by
  let T := s.tangent
  let Y := s.velocity
  let Ω := s.generator.rotation
  have dx := reg.differentiableAt (by norm_num)
  have td (i) : DifferentiableAt ℝ (T i) x :=
    ((reg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have eq : Y = fun z => s.generator.field s.origin+s.scale • Ω (s.position z) := funext s.velocity_eq
  have yd : HasFDerivAt Y (s.scale • Ω.comp (fderiv ℝ s.position x)) x := by
    rw [eq]; exact ((Ω.hasFDerivAt.comp x dx.hasFDerivAt).const_smul s.scale).const_add _
  have dy (i : Fin 2) : dir (basisVector i) Y x=s.scale • Ω (T i x) :=
    DFunLike.congr_fun yd.fderiv _
  have dU : DifferentiableAt ℝ s.speed x := dot_diff yd.differentiableAt yd.differentiableAt
  have dm (i) : DifferentiableAt ℝ (s.mixed i) x := dot_diff yd.differentiableAt (td i)
  have scaleL (a b : V) : dot (s.scale • a) b=s.scale*dot a b := by
    simp [dot,Finset.mul_sum,mul_assoc]
  have scaleR (a b : V) : dot a (s.scale • b)=s.scale*dot a b := by
    simp [dot,Finset.mul_sum,mul_left_comm]
  have ds (i) : partial₂ i s.speed x=s.scale*(2*dot (Y x) (Ω (T i x))) := by
    have eq' := derivative_dot yd.differentiableAt yd.differentiableAt (basisVector i)
    rw [dy,scaleL,scaleR] at eq'
    have comm (a b : V) : dot a b=dot b a := by simp [dot,mul_comm]
    rw [comm (Ω _) (Y x)] at eq'; change dir _ (fun y => dot (Y y) (Y y)) x=_; rw [eq']; ring
  have dm' (k i) : partial₂ k (s.mixed i) x =
      s.scale*dot (Ω (T k x)) (T i x)+dot (Y x) (dir (basisVector k) (T i) x) := by
    have a := derivative_dot yd.differentiableAt (td i) (basisVector k)
    rw [dy,scaleL] at a; exact a
  have partialA (k i) : partial₂ k (fun y => s.connection y i) x =
      partial₂ k (s.mixed i) x/s.speed x - s.mixed i x*partial₂ k s.speed x/s.speed x^2 := by
    have ir := (hasDerivAt_inv speed_ne).hasFDerivAt.comp x dU.hasFDerivAt
    unfold partial₂ connection
    simp only [div_eq_mul_inv]
    change (fderiv ℝ (fun y => s.mixed i y*(Inv.inv ∘ s.speed) y) x) (basisVector k)=_
    rw [fderiv_mul (dm i) ir.differentiableAt,ir.fderiv]
    simp [pow_two]; ring
  have dT (k i : Fin 2) : dir (basisVector k) (T i) x =
      fderiv ℝ (fderiv ℝ s.position) x (basisVector k) (basisVector i) := by
    change (fderiv ℝ (fun y => fderiv ℝ s.position y (basisVector i)) x) (basisVector k) = _
    rw [fderiv_clm_apply ((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl) (differentiableAt_const _)]
    simp
  have mixedEq : dir (basisVector 1) (T 0) x=dir (basisVector 0) (T 1) x := by
    rw [dT,dT]; exact reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  change partial₂ 1 (fun y => s.connection y 0) x - partial₂ 0 (fun y => s.connection y 1) x=_
  rw [partialA,partialA,dm',dm',ds,ds,mixedEq]
  dsimp [curvatureCoeff,T,Y,Ω]; ring

end OrbitSection
end
end Ericksen.Phase
