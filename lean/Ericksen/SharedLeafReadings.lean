import Ericksen.CyclicLeafShears
import Ericksen.LeafSliceIntegral

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 800000 in
/-- Integrate the two forms tangent to the time leaves, invert the resulting
three readings together, and measure the two free time coefficients. -/
theorem integrate_leaf_readings {a : Fin 3 → LeafForm} {z : V} {k₁ k₂ : V → ℝ}
    (sm : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (a i) y)
    (cyc : ∀ᶠ y in 𝓝 z,leafCyclic a k₁ k₂ y)
    (time : ∀ᶠ y in 𝓝 z,∀ A,a 0 y A=A 0)
    (mark : ∀ i A,a i z A=A i) :
    ∃ (c : Chart) (P Q : V → ℝ),placed c c.base.coords=z ∧
      ∀ᶠ y in 𝓝 c.base.coords,ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ Q y ∧ leafReadings a (placed c) P Q y := by
  have closed (i : Fin 3) (nz : i≠0) : ∀ᶠ y in 𝓝 z,∀ v w : V,v 0=0 → w 0=0 → leafExterior (a i) y v w=0 := by
    filter_upwards [cyc,time] with y h t
    intro v w hv hw
    fin_cases i
    · exact (nz rfl).elim
    · simpa [t,hv,hw] using (h v w).2.1
    · simpa [t,hv,hw] using (h v w).2.2
  obtain ⟨X,sX,dX⟩:=horizontal_leaf_primitive (sm.mono fun _ h=>h 1) (closed 1 (by decide))
  obtain ⟨Y,sY,dY⟩:=horizontal_leaf_primitive (sm.mono fun _ h=>h 2) (closed 2 (by decide))
  let f:=fun y : V=>(![y 0,X y,Y y] : V)
  let L:=fun y=>ContinuousLinearMap.pi (![ContinuousLinearMap.proj 0,fderiv ℝ X y,fderiv ℝ Y y] : Fin 3 → V →L[ℝ] ℝ)
  have sf : ContDiff ℝ ∞ f := by
    apply contDiff_pi.mpr;intro i;fin_cases i
    exact (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).contDiff
    exact sX
    exact sY
  have df (y : V) : HasFDerivAt f (L y) y := by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    exact (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ).hasFDerivAt
    exact (sX.differentiable (by decide) y).hasFDerivAt
    exact (sY.differentiable (by decide) y).hasFDerivAt
  have x1:=dX.self_of_nhds (basisVector 1) (by simp [basisVector])
  have x2:=dX.self_of_nhds (basisVector 2) (by simp [basisVector])
  have y1:=dY.self_of_nhds (basisVector 1) (by simp [basisVector])
  have y2:=dY.self_of_nhds (basisVector 2) (by simp [basisVector])
  simp only [mark] at x1 x2 y1 y2
  have det : (jac f z).det=1 := by
    have row0 (j) : jac f z 0 j=basisVector j 0 := by unfold jac;rw [(df z).fderiv];rfl
    have row1 (j) : jac f z 1 j=fderiv ℝ X z (basisVector j) := by unfold jac;rw [(df z).fderiv];rfl
    have row2 (j) : jac f z 2 j=fderiv ℝ Y z (basisVector j) := by unfold jac;rw [(df z).fderiv];rfl
    rw [Matrix.det_fin_three];simp only [row0,row1,row2,x1,x2,y1,y2];simp +decide [basisVector]
  obtain ⟨c,pt,_,inv⟩:=inverse_leaf_readings (Filter.Eventually.of_forall fun y=>sf.contDiffAt (x:=y)) (det ▸ zero_lt_one)
  let S (i : Fin 3) (h : V → ℝ) (y : V):=a i y (basisVector 0)-fderiv ℝ h y (basisVector 0)
  let P:=S 1 X ∘ placed c
  let Q:=S 2 Y ∘ placed c
  have sc (y) (hy : y∈c.source) : ContDiffAt ℝ ∞ (placed c) y := c.smooth.contDiffAt (c.openSource.mem_nhds hy)
  have lim : Tendsto (placed c) (𝓝 c.base.coords) (𝓝 z) := pt ▸ (sc _ c.hasBase).continuousAt.tendsto
  refine ⟨c,P,Q,pt,?_⟩
  filter_upwards [lim.eventually sm,lim.eventually dX,lim.eventually dY,lim.eventually time,inv,c.openSource.mem_nhds c.hasBase] with y reg dx dy t right hy
  have sr (i : Fin 3) (h : V → ℝ) (sh : ContDiff ℝ ∞ h) : ContDiffAt ℝ ∞ (S i h ∘ placed c) y :=
    (((reg i).clm_apply contDiffAt_const).sub (((sh.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const))).comp y (sc _ hy)
  refine ⟨sr _ _ sX,sr _ _ sY,?_⟩
  intro A
  let v:=fderiv ℝ (placed c) y A
  have eq:=right A;rw [(df _).fderiv] at eq
  have t0 : v 0=A 0 := congrFun eq 0
  have t1 : fderiv ℝ X (placed c y) v=A 1 := congrFun eq 1
  have t2 : fderiv ℝ Y (placed c y) v=A 2 := congrFun eq 2
  exact ⟨(t v).trans t0,by change a 1 (placed c y) v=_;rw [leaf_covector_split dx v,t1,t0];rfl,
    by change a 2 (placed c y) v=_;rw [leaf_covector_split dy v,t2,t0];rfl⟩
end
end Ericksen.OneTwist
