import Ericksen.MarkedPolarLogAngle
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix
open private Ericksen.Phase.dir2_eval from Ericksen.PhaseEstimates

/-- Real and imaginary readings of the first complex log derivative. -/
theorem pole_logD_pair {a b : P → ℝ} {p : P} (da : DifferentiableAt ℝ a p) (db : DifferentiableAt ℝ b p) :
    poleLogD (fun y => (a y:ℂ)+Complex.I*(b y:ℂ)) p =
      ((dir (basisVector 0) a p+dir (basisVector 1) b p:ℝ):ℂ)+
      Complex.I*((dir (basisVector 0) b p-dir (basisVector 1) a p:ℝ):ℂ) := by
  have d := (Complex.ofRealCLM.hasFDerivAt.comp p da.hasFDerivAt).add
    ((Complex.ofRealCLM.hasFDerivAt.comp p db.hasFDerivAt).const_mul Complex.I)
  change HasFDerivAt (fun y => (a y:ℂ)+Complex.I*(b y:ℂ)) _ p at d
  simp [poleLogD,dir,d.fderiv]
  ring_nf;simp [Complex.I_sq];ring

/-- At a real C² limit, the homogeneous log equation splits into the two
real equations on p. 170, with a single mixed derivative by symmetry. -/
theorem pole_log_real_equations {f : P → ℝ} {p : P} (reg : ContDiffAt ℝ 2 f p)
    (law : poleLogForcing (fun z => (f z:ℂ)) p=0) :
    let A := dir (basisVector 0) f
    let B := dir (basisVector 1) f
    dir (basisVector 0) A p-dir (basisVector 1) B p+2*A p=0 ∧ dir (basisVector 0) B p+B p=0 := by
  intro A B
  have df := reg.differentiableAt (by decide)
  have d (j : Fin 2) : DifferentiableAt ℝ (dir (basisVector j) f) p :=
    ((reg.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have first : (fun z => poleLogD (fun y => (f y:ℂ)) z + 2*(f z:ℂ)) =ᶠ[𝓝 p]
      fun z => ((A z+2*f z:ℝ):ℂ)+Complex.I*((-B z:ℝ):ℂ) := by
    filter_upwards [reg.eventually (by decide)] with z hz
    have r := pole_logD_pair (hz.differentiableAt (by decide)) (differentiableAt_const (0:ℝ))
    simp [A,B,dir] at r ⊢; rw [r];ring
  have pair := pole_logD_pair ((d 0).add (df.const_mul 2)) (d 1).neg
  change poleLogD _ p=0 at law
  rw [(pole_logD_congr first).self_of_nhds,pair] at law
  have sym : dir (basisVector 1) A p=dir (basisVector 0) B p := by
    rw [Ericksen.Phase.dir2_eval f _ _ p reg,Ericksen.Phase.dir2_eval f _ _ p reg]
    exact reg.isSymmSndFDerivAt (by norm_num [minSmoothness]) _ _
  have da : DifferentiableAt ℝ A p := d 0
  have db : DifferentiableAt ℝ B p := d 1
  have re := congrArg Complex.re law
  have im := congrArg Complex.im law
  have plus (j : Fin 2) : dir (basisVector j) (fun y => A y+2*f y) p=dir (basisVector j) A p+2*dir (basisVector j) f p := by
    simp [dir,fderiv_add da (df.const_mul 2),fderiv_const_mul df]
  have neg (j : Fin 2) : dir (basisVector j) (fun y => -B y) p= -dir (basisVector j) B p := by simp [dir]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im,zero_mul,one_mul,add_zero,
    zero_sub,sub_zero,neg_zero,zero_add,plus,neg] at re im
  change dir (basisVector 0) (fun y => A y+2*f y) p+dir (basisVector 1) (fun y => -B y) p=0 at re
  rw [plus,neg] at re
  change dir (basisVector 0) A p+2*A p + -dir (basisVector 1) B p=0 at re
  change dir (basisVector 0) (fun y => -B y) p-dir (basisVector 1) (fun y => A y+2*f y) p=0 at im
  rw [neg,plus] at im
  change -dir (basisVector 0) B p-(dir (basisVector 1) A p+2*B p)=0 at im
  constructor <;> linarith

/-- A bounded solution of v' = −k v on an entire left ray vanishes for
every positive k. The bound is needed only on that ray. -/
theorem pole_left_bounded_mode {v : ℝ → ℝ} {a k M : ℝ} (pk : 0<k)
    (bounded : ∀ t,t<a → |v t|≤M) (ode : ∀ t,t<a → HasDerivAt v (-k*v t) t) :
    ∀ t,t<a → v t=0 := by
  let F (s : ℝ) := Real.exp (k*s)*v s
  have zero (s : ℝ) (hs : s<a) : HasDerivAt F 0 s := by
    convert (((hasDerivAt_id s).const_mul k).exp.mul (ode s hs)) using 1;dsimp;ring
  intro t ht
  have eq := isOpen_Iio.eqOn_of_deriv_eq (f:=F) (g:=fun _ => F t) (convex_Iio a).isPreconnected
    (fun s hs => (zero s hs).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun s hs => (zero s hs).deriv.trans (deriv_const _ _).symm) ht rfl
  have decay : Tendsto F atBot (𝓝 0) := by
    apply (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot pk)).zero_mul_isBoundedUnder_le
    exact isBoundedUnder_of_eventually_le ((eventually_lt_atBot a).mono fun s hs => bounded s hs)
  have tail : (fun _ : ℝ => F t) =ᶠ[atBot] F := (eventually_lt_atBot a).mono fun s hs => (eq hs).symm
  have h : F t=0 := tendsto_nhds_unique (tendsto_const_nhds.congr' tail) decay
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

/-- Every real C² homogeneous limit with bounded first partials on the
lifted left half-plane has zero angular and radial partials there. -/
theorem pole_real_log_limit_rigidity {f : P → ℝ} {a M : ℝ}
    (reg : ∀ p : P,p 0<a → ContDiffAt ℝ 2 f p)
    (law : ∀ p : P,p 0<a → poleLogForcing (fun y => (f y:ℂ)) p=0)
    (bounded : ∀ p : P,p 0<a → ∀ j : Fin 2,|dir (basisVector j) f p|≤M) :
    ∀ p : P,p 0<a → ∀ j : Fin 2,dir (basisVector j) f p=0 := by
  have along (g : P → ℝ) (θ s : ℝ) (dg : DifferentiableAt ℝ g ![s,θ]) :
      HasDerivAt (fun t => g ![t,θ]) (dir (basisVector 0) g ![s,θ]) s := by
    have path : HasDerivAt (fun t : ℝ => (![t,θ]:P)) (basisVector 0) s := by
      apply hasDerivAt_pi.mpr;intro j;fin_cases j
      · simpa [basisVector] using hasDerivAt_id s
      · simpa [basisVector] using hasDerivAt_const s θ
    exact dg.hasFDerivAt.comp_hasDerivAt s path
  have d (j : Fin 2) (p : P) (hp : p 0<a) : DifferentiableAt ℝ (dir (basisVector j) f) p :=
    (((reg p hp).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have swap (p : P) : ![p 0,p 1]=p := by ext k;fin_cases k <;> rfl
  have angular (p : P) (hp : p 0<a) : dir (basisVector 1) f p=0 := by
    rw [←swap p];apply pole_left_bounded_mode (v:=fun t => dir (basisVector 1) f ![t,p 1]) (a:=a) (k:=1) (M:=M) zero_lt_one _ _ _ hp
    · exact fun t ht => bounded ![t,p 1] ht 1
    · intro t ht
      have eq := (pole_log_real_equations (reg ![t,p 1] ht) (law _ ht)).2
      convert along _ _ t (d 1 _ ht) using 1;linarith
  intro p hp j;fin_cases j
  · rw [←swap p];apply pole_left_bounded_mode (v:=fun t => dir (basisVector 0) f ![t,p 1]) (a:=a) (k:=2) (M:=M) (by norm_num) _ _ _ hp
    · exact fun t ht => bounded ![t,p 1] ht 0
    · intro t ht
      let z : P := ![t,p 1]
      have loc : ∀ᶠ y : P in 𝓝 z,y 0<a := (continuous_apply 0).continuousAt.eventually_lt continuousAt_const ht
      have near : dir (basisVector 1) f =ᶠ[𝓝 z] (fun _ => 0) :=
        loc.mono fun y hy => angular y hy
      have second : dir (basisVector 1) (dir (basisVector 1) f) z=0 := by simp [dir,near.fderiv_eq]
      have eq := (pole_log_real_equations (reg z ht) (law z ht)).1
      rw [second] at eq
      convert along _ _ t (d 0 z ht) using 1;linarith
  · exact angular p hp
/-- Unit modulus fixes the imaginary part of a normalized blow-up at
every finite scale. The scale is positive and the centered phase is one. -/
theorem pole_normalized_line_imag {A : ℝ} (pos : 0<A) {z : ℂ}
    (unit : ‖1+Complex.I*(A:ℂ)*z‖=1) : 2*z.im=A*Complex.normSq z := by
  have sq := congrArg (fun n : ℝ => n^2) unit
  dsimp only at sq
  rw [Complex.sq_norm] at sq
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at sq ⊢
  apply (mul_left_cancel₀ pos.ne' : A*_ = A*_ → _)
  nlinarith only [sq]

/-- A convergent sequence of normalized unit-angle readings at scales
tending to zero has real limit, pointwise on any chosen compactness domain. -/
theorem pole_normalized_limit_real {A : ℕ → ℝ} {z : ℕ → ℂ} {v : ℂ}
    (pos : ∀ n,0<A n) (small : Tendsto A atTop (𝓝 0)) (lim : Tendsto z atTop (𝓝 v))
    (unit : ∀ n,‖1+Complex.I*(A n:ℂ)*z n‖=1) : v.im=0 := by
  have lhs := (Complex.continuous_im.continuousAt.tendsto.comp lim).const_mul 2
  have rhs := small.mul (Complex.continuous_normSq.continuousAt.tendsto.comp lim)
  have eq := tendsto_nhds_unique (lhs.congr' (Eventually.of_forall fun n => pole_normalized_line_imag (pos n) (unit n))) rhs
  simpa using eq
end
end Ericksen.Plane.Dilation
