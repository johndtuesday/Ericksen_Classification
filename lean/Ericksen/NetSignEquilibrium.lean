import Ericksen.NetSignChart
namespace Ericksen.OneTwist
open Set Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open Ericksen.Plane.ScrewExterior
noncomputable section

/-- Every trial elastic stress transforms by orthogonal conjugation, for
the same energy evaluated at the same two invariants. -/
theorem net_sign_elastic (s : Fin 3 → Bool) (c : Chart) (W : Pair → ℝ) (y : V) :
    elastic (netSignChart s c) W y=BlockStress.conjugate (signMatrix s) (elastic c W (netSignEquiv s y)) := by
  simp only [elastic,net_sign_spatial_tensor,BlockStress.pair_conj _ _ (net_sign_orthogonal s),
    BlockStress.adjugate_conj _ _ (net_sign_orthogonal s)]
  simp only [BlockStress.conjugate,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]

/-- Pulling back a scalar component and multiplying it by a nonzero
constant transports its total derivative with the corresponding axis sign. -/
theorem net_sign_scaled_partial (s : Fin 3 → Bool) (u : V → ℝ) {a : ℝ} (nz : a≠0) (i : Fin 3) (y : V) :
    pd i (fun x=>a*u (netSignEquiv s x)) y=a*(netSign s i*pd i u (netSignEquiv s y)) := by
  let R : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (M:=ℝ) (Units.mk0 a nz)).toContinuousLinearEquiv
  change fderiv ℝ (R ∘ (u ∘ netSignEquiv s)) y (basisVector i)=_
  rw [R.comp_fderiv]
  change a*pd i (u ∘ netSignEquiv s) y=_
  rw [net_sign_partial]

/-- Both tensor signs and the derivative sign in the divergence leave
exactly the free vector index sign. This holds for a general stress field. -/
theorem net_sign_divergence (s : Fin 3 → Bool) (T : V → Mat) (y : V) (i : Fin 3) :
    divergence (fun z=>BlockStress.conjugate (signMatrix s) (T (netSignEquiv s z))) y i=
      netSign s i*divergence T (netSignEquiv s y) i := by
  unfold divergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  have ne (k) : netSign s k≠0:=left_ne_zero_of_mul ((net_sign_unit s k).trans_ne one_ne_zero)
  have eq : (fun z=>BlockStress.conjugate (signMatrix s) (T (netSignEquiv s z)) i j)=
      (fun z=>(netSign s i*netSign s j)*T (netSignEquiv s z) i j) := by funext z;rw [net_sign_conjugate_entry];ring
  rw [eq]
  change pd j (fun z=>(netSign s i*netSign s j)*T (netSignEquiv s z) i j) y=netSign s i*pd j (fun z=>T z i j) (netSignEquiv s y)
  rw [net_sign_scaled_partial s (fun z=>T z i j) (mul_ne_zero (ne i) (ne j))]
  linear_combination (netSign s i*pd j (fun z=>T z i j) (netSignEquiv s y))*net_sign_unit s j

/-- Independent coordinate reversals in both physical spaces preserve
the original incompressibility predicate. Each trial energy receives
its own pulled-back pressure on its own open set. -/
theorem net_sign_incompressible (s : Fin 3 → Bool) {c : Chart} (inc : incompressible c) :
    incompressible (netSignChart s c) := by
  let b:=netSignChart s c
  let R:=netSignEquiv s
  have mark : R (placed b b.base.coords)=placed c c.base.coords := (congrArg R (net_sign_chart_mark s c)).trans (net_sign_invol _ _)
  obtain ⟨N,op,mem,sub,eq⟩:=inc.1
  refine ⟨⟨R ⁻¹' N,op.preimage R.continuous,?_,fun _ h=>sub h,?_⟩,?_⟩
  · change netSignEquiv s (netSignEquiv s c.base.coords)∈N;rwa [net_sign_invol]
  · intro x hx
    change (gradient (netSignChart s c).place x).det=1
    rw [show gradient (netSignChart s c).place x=_ from net_sign_gradient s c.place x,net_sign_conjugate_det];exact eq _ hx
  · intro Ω W opΩ hΩ reg
    have pair (y : V) : tracePair (spatialB b y)=tracePair (spatialB c (R y)) := by
      rw [net_sign_spatial_tensor,BlockStress.pair_conj _ _ (net_sign_orthogonal s)]
    change tracePair (spatialB b (placed b b.base.coords))∈Ω at hΩ
    rw [pair,mark] at hΩ
    obtain ⟨p,U,ou,inside,subU,law⟩:=inc.2 Ω W opΩ hΩ reg
    refine ⟨p ∘ R,R ⁻¹' U,ou.preimage R.continuous,by change R (placed b b.base.coords)∈U;rwa [mark],
      fun _ h=>subU h,?_⟩
    intro y hy
    obtain ⟨en,dp,force⟩:=law _ hy
    refine ⟨(pair y).symm ▸ en,dp.comp y R.differentiableAt,?_⟩
    intro i
    have sig : elastic b W=fun z=>BlockStress.conjugate (signMatrix s) (elastic c W (R z)) := funext (net_sign_elastic s c W)
    change divergence (elastic b W) y i=pd i (p ∘ netSignEquiv s) y
    rw [sig,net_sign_divergence,net_sign_partial,force i];rfl
end
end Ericksen.OneTwist
