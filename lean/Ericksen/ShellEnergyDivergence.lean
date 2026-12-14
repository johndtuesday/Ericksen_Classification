import Ericksen.DifferentiatedShellEquation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology MeasureTheory

/-- The anisotropic longitude coefficient in the signed shell equation. -/
def shellA (ω s : ℝ) := (Real.sin s^2)⁻¹+ω^2

/-- Positive principal energy of a scalar, including the area factor. -/
def shellGradientEnergy (v : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ) :=
  Real.sin z.1*((shellT v z.1 z.2)^2+shellA ω z.1*(shellP v z.1 z.2)^2)

/-- The scaled flux obtained by testing the homogeneous equation against η²v. -/
def shellTestFlux (v η : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s:=z.1;let t:=z.2;let b:=Real.sin s*(η s t)^2*v s t
  (b*shellT v s t,b*shellA ω s*shellP v s t)

/-- Cartesian divergence on the unwrapped angular plane. -/
def shellDiv (J : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :=
  fderiv ℝ (fun y=>(J y).1) z (1,0)+fderiv ℝ (fun y=>(J y).2) z (0,1)

/-- The cutoff flux is C¹ on regular patches for every C² solution and C¹ test. -/
theorem shell_test_flux_regular (v η : ℝ → ℝ → ℝ) (ω : ℝ) (z : ℝ × ℝ)
    (vr : ContDiffAt ℝ 2 (Function.uncurry v) z) (er : ContDiffAt ℝ 1 (Function.uncurry η) z)
    (ns : Real.sin z.1≠0) : ContDiffAt ℝ 1 (shellTestFlux v η ω) z := by
  have s : ContDiffAt ℝ 1 (fun y : ℝ × ℝ=>Real.sin y.1) z:=(Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have a : ContDiffAt ℝ 1 (fun y : ℝ × ℝ=>shellA ω y.1) z:=((s.pow 2).inv (pow_ne_zero 2 ns)).add contDiffAt_const
  have b:= (s.mul (er.pow 2)).mul (vr.of_le (show (1:WithTop ℕ∞)≤2 by decide))
  obtain ⟨t,p⟩:=shell_partial_regular v 1 z vr
  exact (b.mul t).prodMk ((b.mul a).mul p)

/-- Local divergence of the squared-cutoff energy flux, retaining the
two cutoff derivatives and the signed angular drift. -/
theorem shell_test_divergence (v η : ℝ → ℝ → ℝ) (ω s t : ℝ)
    (vr : ContDiffAt ℝ 2 (Function.uncurry v) (s,t)) (er : ContDiffAt ℝ 1 (Function.uncurry η) (s,t))
    (ns : Real.sin s≠0) (law : shellOperator ω v s t=0) :
    let S:=Real.sin s;let A:=shellA ω s;let w:=v s t;let T:=shellT v s t;let P:=shellP v s t
    let e:=η s t;let l:=shellT η s t;let m:=shellP η s t
    shellDiv (shellTestFlux v η ω) (s,t)=
      S*e^2*(T^2+A*P^2+5*ω*w*P-6*w^2)+2*S*e*w*(l*T+A*m*P) := by
  intro S A w T P e l m
  let z:=(s,t)
  have cx : HasDerivAt (fun x=>(x,t)) (1,0) s:=(hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have cy : HasDerivAt (fun y=>(s,y)) (0,1) t:=(hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have xx (f : ℝ → ℝ → ℝ) (d : DifferentiableAt ℝ (Function.uncurry f) z) :
      HasDerivAt (fun x=>f x t) (shellT f s t) s:=by
    have h:=d.hasFDerivAt.comp_hasDerivAt s cx;exact h.differentiableAt.hasDerivAt
  have yy (f : ℝ → ℝ → ℝ) (d : DifferentiableAt ℝ (Function.uncurry f) z) :
      HasDerivAt (f s) (shellP f s t) t:=(d.hasFDerivAt.comp_hasDerivAt t cy).differentiableAt.hasDerivAt
  obtain ⟨gr,pr⟩:=shell_partial_regular v 1 z vr
  have dx:=((((Real.hasDerivAt_sin s).mul ((xx η (er.differentiableAt le_rfl)).pow 2)).mul (xx v (vr.differentiableAt (by decide)))).mul (xx _ (gr.differentiableAt le_rfl)))
  have dy:=((((((yy η (er.differentiableAt le_rfl)).pow 2).const_mul S).mul (yy v (vr.differentiableAt (by decide)))).mul_const A).mul (yy _ (pr.differentiableAt le_rfl)))
  let J:=shellTestFlux v η ω
  have j:=(shell_test_flux_regular v η ω z vr er ns).differentiableAt le_rfl
  have jx:=j.fst.hasFDerivAt.comp_hasDerivAt s cx
  have jy:=j.snd.hasFDerivAt.comp_hasDerivAt t cy
  have a : fderiv ℝ (fun y=>(J y).1) z (1,0)=_ := jx.unique dx
  have b : fderiv ℝ (fun y=>(J y).2) z (0,1)=_ := jy.unique dy
  change fderiv ℝ (fun y=>(J y).1) z (1,0)+fderiv ℝ (fun y=>(J y).2) z (0,1)=_
  rw [a,b]
  change shellT (shellT v) s t+Real.cos s/S*T+A*shellP (shellP v) s t-5*ω*P+6*w=0 at law
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  dsimp only [e,l,m,T,P,w,S,A] at law ⊢
  linear_combination (norm:=field_simp [ns] <;> ring) Real.sin s*(η s t)^2*v s t*law
end
end Ericksen.Plane.Dilation
