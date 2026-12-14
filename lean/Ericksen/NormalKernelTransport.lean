import Ericksen.RulingTransportUniqueness
import Ericksen.ClockLeafSpacing
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Advance only the normal coordinate. The two leaf labels are fixed. -/
def normalStep (t : ℝ) (y : V) : V := y+t • basisVector 0

/-- Evaluation of the Cartesian derivative in the coordinate-zero direction
is the signed-time derivative along a normal-coordinate line. -/
theorem normal_step_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V→E} (y : V) (t : ℝ) (d : DifferentiableAt ℝ f (normalStep t y)) :
    HasDerivAt (fun s=>f (normalStep s y)) (pd 0 f (normalStep t y)) t := by
  have path : HasDerivAt (fun s=>normalStep s y) (basisVector 0) t := by
    simpa [normalStep] using ((hasDerivAt_id t).smul_const (basisVector (0:Fin 3))).const_add y
  exact d.hasFDerivAt.comp_hasDerivAt t path

/-- For a continuous operator satisfying the mixed Riccati equation along
normal-coordinate lines, its entire kernel is the same on neighboring
slices. One signed-time neighborhood works for all test vectors. -/
theorem normal_riccati_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : V→E→L[ℝ]E} {L : V→ℝ} {x : V} (cont : ContinuousAt S x) (cl : ContinuousAt L x)
    (ode : ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ v : E,let y:=normalStep z.1 z.2
      HasDerivAt (fun s=>S (normalStep s z.2) v) ((-L y) • S y (S y v)) z.1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ v : E,S z.2 v=0 ↔ S (normalStep z.1 z.2) v=0 := by
  have ct : Continuous (fun z : ℝ×V=>normalStep z.1 z.2):=continuous_snd.add (continuous_fst.smul continuous_const)
  have lim : Tendsto (fun z : ℝ×V=>normalStep z.1 z.2) (𝓝 (0,x)) (𝓝 x):=by simpa [normalStep] using ct.tendsto (0,x)
  let C:=‖L x‖*‖S x‖+1
  have bnd : ∀ᶠ y in 𝓝 x,‖L y‖*‖S y‖<C := (cl.norm.mul cont.norm).eventually_lt continuousAt_const (lt_add_one _)
  have forward : ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ v : E,S z.2 v=0 → S (normalStep z.1 z.2) v=0 := by
    apply (ruling_transport_family (H:=fun t y v=>S (normalStep t y) v) (P:=fun _ _=>True) (C:=C) ?_).mono
    · intro z h v hv; apply h v trivial;simpa [normalStep] using hv
    · filter_upwards [ode,lim.eventually bnd] with z d b
      intro v _
      refine ⟨_,d v,?_⟩
      let y:=normalStep z.1 z.2
      change ‖(-L y) • S y (S y v)‖≤C*‖S y v‖
      rw [norm_smul,norm_neg]
      exact (mul_le_mul_of_nonneg_left ((S y).le_opNorm (S y v)) (norm_nonneg _)).trans
        (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right b.le (norm_nonneg _))
  have back : Tendsto (fun z : ℝ×V=>(-z.1,normalStep z.1 z.2)) (𝓝 (0,x)) (𝓝 (0,x)) := by
    simpa only [neg_zero] using continuous_fst.neg.continuousAt.tendsto.prodMk_nhds lim
  filter_upwards [forward,back.eventually forward] with z h inv
  intro v; refine ⟨h v,fun hv=>?_⟩
  simpa [normalStep,neg_smul,add_assoc] using inv v hv

/-- The coordinate mixed shape as a linear endomorphism of the two leaf
components. Input and output conventions agree with shapeEntry. -/
def rulingShapeMap (X N : V→V) (y : V) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
  let S:=shapeEntry X N
  let row (a : Fin 3):=S 1 a y • ContinuousLinearMap.fst ℝ ℝ ℝ+S 2 a y • ContinuousLinearMap.snd ℝ ℝ ℝ
  (row 1).prod (row 2)

/-- The actual mixed shape is continuous at a C² immersed chart and normal. -/
theorem ruling_shape_continuous {X N : V→V} {x : V} (sx : ContDiffAt ℝ 2 X x)
    (sn : ContDiffAt ℝ 2 N x) (inj : Function.Injective (fderiv ℝ X x)) : ContinuousAt (rulingShapeMap X N) x := by
  have s (i a : Fin 3) : ContinuousAt (shapeEntry X N i a) x :=
    (contDiffAt_pi.mp (shape_column_regular sx sn inj i) a).continuousAt
  let row (a : Fin 3) (y : V):=shapeEntry X N 1 a y • ContinuousLinearMap.fst ℝ ℝ ℝ+shapeEntry X N 2 a y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have sr (a : Fin 3) : ContinuousAt (row a) x:=((s 1 a).smul continuousAt_const).add ((s 2 a).smul continuousAt_const)
  let pair : (((ℝ×ℝ)→L[ℝ]ℝ)×((ℝ×ℝ)→L[ℝ]ℝ)) ≃ₗ[ℝ] ((ℝ×ℝ)→L[ℝ](ℝ×ℝ)):=ContinuousLinearMap.prodₗ ℝ
  exact pair.toContinuousLinearEquiv.continuous.continuousAt.comp ((sr 1).prodMk (sr 2))

/-- The four component equations from C.2 imply equality of the full shape
kernels in fixed leaf coordinates, including at a planar point. -/
theorem spacing_preserves_kernel {X N : V→V} {L : V→ℝ} {x : V}
    (sx : ContDiffAt ℝ 2 X x) (sn : ContDiffAt ℝ 2 N x) (cl : ContinuousAt L x)
    (inj : Function.Injective (fderiv ℝ X x)) (law : ∀ᶠ y in 𝓝 x,clockSpacingAt X N L y) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x),∀ v : ℝ×ℝ,rulingShapeMap X N z.2 v=0 ↔ rulingShapeMap X N (normalStep z.1 z.2) v=0 := by
  apply normal_riccati_kernel (L:=L) (ruling_shape_continuous sx sn inj) cl
  have ct : Continuous (fun z : ℝ×V=>normalStep z.1 z.2):=continuous_snd.add (continuous_fst.smul continuous_const)
  have lim : Tendsto (fun z : ℝ×V=>normalStep z.1 z.2) (𝓝 (0,x)) (𝓝 x):=by simpa [normalStep] using ct.tendsto (0,x)
  have reg : ∀ᶠ y in 𝓝 x,∀ i a : Fin 3,DifferentiableAt ℝ (shapeEntry X N i a) y := by
    apply eventually_all.mpr;intro i;apply eventually_all.mpr;intro a
    exact ((contDiffAt_pi.mp (shape_column_regular sx sn inj i) a).eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide)
  filter_upwards [lim.eventually law,lim.eventually reg] with z h d
  intro v
  let y:=normalStep z.1 z.2
  let S:=shapeEntry X N
  have row (a : Fin 3) (ha : a≠0) : HasDerivAt (fun t=>S 1 a (normalStep t z.2)*v.1+S 2 a (normalStep t z.2)*v.2)
      (-L y*(S 1 a y*(S 1 1 y*v.1+S 2 1 y*v.2)+S 2 a y*(S 1 2 y*v.1+S 2 2 y*v.2))) z.1 := by
    convert ((normal_step_derivative z.2 z.1 (d 1 a)).mul_const v.1).add ((normal_step_derivative z.2 z.1 (d 2 a)).mul_const v.2) using 1
    dsimp only [S,y]
    rw [h.2.1 1 a (by decide) ha,h.2.1 2 a (by decide) ha];ring
  exact (row 1 (by decide)).prodMk (row 2 (by decide))

end
end Ericksen.Repeated
