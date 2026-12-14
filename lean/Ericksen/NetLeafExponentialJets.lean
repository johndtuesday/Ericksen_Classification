import Ericksen.NetLogStateColumns
namespace Ericksen.OneTwist
open Set Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- First Cartesian derivative of exp(a f) expressed in the unit net frame. -/
theorem net_leaf_exp_first (L : Fin 3 → V → ℝ) (a : ℝ) {f : V → ℝ} {x : V}
    (df : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun z=>Real.exp (a*f z)) x = a*Real.exp (L i x+a*f x)*netD L i f x := by
  unfold pd
  rw [(df.hasFDerivAt.const_mul a).exp.fderiv]
  change Real.exp (a*f x)*(a*pd i f x)=_
  rw [net_pd_from_frame,Real.exp_add]
  unfold netLapse
  ring

/-- Second Cartesian derivative in terms of the frame gradient, its
directional derivative, and the varying Lamé factor. -/
theorem net_leaf_exp_second {L : Fin 3 → V → ℝ} {f : V → ℝ} {x : V} (a : ℝ) (i : Fin 3)
    (near : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z) (lr : ContDiffAt ℝ ∞ (L i) x) :
    pd i (pd i (fun z=>Real.exp (a*f z))) x = Real.exp (2*L i x+a*f x)*
      (a*netD L i (netD L i f) x+a*netD L i (L i) x*netD L i f x+a^2*(netD L i f x)^2) := by
  have reg:=near.self_of_nhds
  have sg : ContDiffAt ℝ ∞ (netD L i f) x := by
    rw [funext (netD_eq L i f)]
    exact lr.neg.exp.mul (pd_smooth reg i)
  have eq := near.mono fun z hz=>net_leaf_exp_first L a (hz.differentiableAt (by decide)) i
  have d := (((lr.differentiableAt (by decide)).hasFDerivAt.add
    ((reg.differentiableAt (by decide)).hasFDerivAt.const_mul a)).exp.const_mul a).mul
    (sg.differentiableAt (by decide)).hasFDerivAt
  rw [pd_congr eq i]
  change fderiv ℝ _ x _=_
  rw [d.fderiv]
  change _*(pd i (netD L i f) x) + netD L i f x * (a*(Real.exp (L i x+a*f x)*(pd i (L i) x+a*pd i f x)))=_
  rw [net_pd_from_frame L i (netD L i f),net_pd_from_frame L i (L i),net_pd_from_frame L i f]
  rw [show 2*L i x+a*f x=L i x+(L i x+a*f x) by ring,Real.exp_add (L i x) (L i x+a*f x)]
  unfold netLapse
  ring
end
end Ericksen.OneTwist
