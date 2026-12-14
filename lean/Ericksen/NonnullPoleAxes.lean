import Ericksen.NullLeafConstants
import Ericksen.NetPoleCurvatureRows
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Reconstruct a physical vector from its time, radial-label, and
height-label components. This is a linear map for every ordering. -/
def poleAxes (n i j : Fin 3) : V →L[ℝ] V :=
  (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).smulRight (basisVector n) +
  (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ).smulRight (basisVector i) +
  (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).smulRight (basisVector j)

/-- The three component readings invert physical axis reconstruction. -/
theorem pole_axes_expand (n i j : Fin 3) (ij : i≠j) (ni : n≠i) (nj : n≠j) (v : V) :
    poleAxes n i j (![v n,v i,v j] : V)=v := by
  funext k
  have all : k=n ∨ k=i ∨ k=j := by fin_cases n <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases all with h|h|h <;> subst k <;>
    simp [poleAxes,ContinuousLinearMap.smulRight_apply,basisVector,ij,ni,nj,ij.symm,ni.symm,nj.symm]

/-- On the tangent plane to any prescribed principal leaf a linear
reading is exactly its two tangential components. -/
theorem pole_tangent_read (n i j : Fin 3) (ij : i≠j) (ni : n≠i) (nj : n≠j)
    (g : V → ℝ) (y v : V) (tangent : v n=0) :
    fderiv ℝ g y v=v i*pd i g y+v j*pd j g y := by
  have h:=pole_axes_expand n i j ij ni nj v
  change v n • basisVector n+v i • basisVector i+v j • basisVector j=v at h
  conv_lhs => rw [←h,tangent,zero_smul,zero_add,map_add,map_smul,map_smul]
  rfl

/-- Vanishing tangential derivatives on a neighborhood give one analytic
function of the original time coordinate, simultaneously on nearby leaves. -/
theorem pole_function_of_time {n i j : Fin 3} {p : V} {f : V → ℝ}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (an : AnalyticAt ℝ f p)
    (di : ∀ᶠ y in 𝓝 p,pd i f y=0) (dj : ∀ᶠ y in 𝓝 p,pd j f y=0) :
    ∃ q : ℝ → ℝ,AnalyticAt ℝ q (p n) ∧ ∀ᶠ y in 𝓝 p,f y=q (y n) := by
  let S:=poleAxes n i j
  let R:=fun y : V=>(![y n,y i,y j] : V)
  have inv (y) : S (R y)=y := pole_axes_expand n i j ij ni nj y
  have ar (y) : AnalyticAt ℝ R y := by
    apply analyticAt_pi_iff.mpr;intro k;fin_cases k
    exact (ContinuousLinearMap.proj n : V →L[ℝ] ℝ).analyticAt _
    exact (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _
    exact (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).analyticAt _
  have af : AnalyticAt ℝ (f ∘ S) (R p) := (show AnalyticAt ℝ f (S (R p)) by rw [inv];exact an).comp (S.analyticAt _)
  have lim : Tendsto S (𝓝 (R p)) (𝓝 p) := by simpa only [inv] using (S.continuous.continuousAt (x:=R p)).tendsto
  have slots : S (basisVector 1)=basisVector i ∧ S (basisVector 2)=basisVector j := by
    simp [S,poleAxes,ContinuousLinearMap.smulRight_apply,basisVector]
  have row {k h : Fin 3} (axis : S (basisVector k)=basisVector h)
      (zero : ∀ᶠ y in 𝓝 p,pd h f y=0) : pd k (f ∘ S) =ᶠ[𝓝 (R p)] 0 := by
    filter_upwards [lim.eventually (an.eventually_analyticAt.and zero)] with y hy
    unfold pd;rw [fderiv_comp y hy.1.differentiableAt S.differentiableAt,S.fderiv,ContinuousLinearMap.comp_apply,axis]
    exact hy.2
  obtain ⟨aq,factor⟩:=null_leaf_constant af (row slots.1 di) (row slots.2 dj)
  refine ⟨_,aq,?_⟩
  filter_upwards [(ar p).continuousAt.tendsto.eventually factor] with y hy
  simpa only [Function.comp_apply,inv] using hy
end
end Ericksen.OneTwist
