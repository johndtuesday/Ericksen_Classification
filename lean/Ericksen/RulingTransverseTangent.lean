import Ericksen.RulingSectionDirection
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- The transverse derivative of the reparametrized surface is tangent
to the physical leaf. The zero clock component is proved by differentiating
the seed's initial-leaf identity on a neighborhood. -/
theorem ruling_transverse_tangent {X N : V→V} {L : V→ℝ} {σ : ℝ×ℝ→V} {y : V}
    (ds : DifferentiableAt ℝ σ (y 1,y 2))
    (hz : ∀ᶠ w in 𝓝 (y 1,y 2),σ w 0=0)
    (dx : DifferentiableAt ℝ X (normalStep (y 0) (σ (y 1,y 2))))
    (ch : normalChart X N L (normalStep (y 0) (σ (y 1,y 2)))) :
    dot (N (normalStep (y 0) (σ (y 1,y 2)))) (pd 2 (fun w : V=>X (normalStep (w 0) (σ (w 1,w 2)))) y)=0 := by
  let p:=normalStep (y 0) (σ (y 1,y 2))
  let b:=fderiv ℝ σ (y 1,y 2) (0,1)
  let pr (i : Fin 3) : V→L[ℝ]ℝ:=ContinuousLinearMap.proj i
  have dc:=(pr 0).hasFDerivAt.comp (y 1,y 2) ds.hasFDerivAt
  have flat : HasFDerivAt (fun w=>σ w 0) (0 : (ℝ×ℝ)→L[ℝ]ℝ) (y 1,y 2):=(hasFDerivAt_const 0 _).congr_of_eventuallyEq hz
  have hb : b 0=0:=DFunLike.congr_fun (dc.unique flat) ((0:ℝ),(1:ℝ))
  have data:=ds.hasFDerivAt.comp y ((pr 1).hasFDerivAt.prodMk (pr 2).hasFDerivAt)
  have jet:=dx.hasFDerivAt.comp y (data.add ((pr 0).smulRight (basisVector 0)).hasFDerivAt)
  have pt : pd 2 (fun w : V=>X (normalStep (w 0) (σ (w 1,w 2)))) y=fderiv ℝ X p b:=by
    unfold pd; rw [show fderiv ℝ (fun w : V=>X (normalStep (w 0) (σ (w 1,w 2)))) y=_ from jet.fderiv]
    simp [p,b,pr,basisVector]
  rw [pt,ruling_horizontal_components hb,map_add,map_smul,map_smul]
  change dotProduct _ (_+_)=0
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,show dotProduct (N p) (fderiv ℝ X p (basisVector 1))=0 from ch.self_of_nhds.2.2.2 1 (by decide),show dotProduct (N p) (fderiv ℝ X p (basisVector 2))=0 from ch.self_of_nhds.2.2.2 2 (by decide)]
  simp

end
end Ericksen.Repeated
