import Ericksen.PositiveLeafCharts
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A smooth closed one-form is the actual full derivative of a scalar
smooth throughout a neighborhood of the mark. -/
theorem smooth_leaf_primitive {a : LeafForm} {z : V} (sm : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ a y)
    (closed : ∀ᶠ y in 𝓝 z,∀ A B,leafExterior a y A B=0) :
    ∃ T : V → ℝ,∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ T y ∧ HasFDerivAt T (a y) y := by
  obtain ⟨T,dt⟩:=pressure_of_closed_form a z ((sm.and closed).mono fun y ⟨s,h⟩=>
    ⟨s.of_le (by decide),fun A B=>sub_eq_zero.mp (h A B)⟩)
  obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp (sm.and dt)
  have sT : ContDiffOn ℝ ∞ T U := by
    apply (contDiffOn_infty_iff_fderiv_of_isOpen op).mpr
    refine ⟨fun y h=>(sub h).2.differentiableAt.differentiableWithinAt,?_⟩
    exact (show ContDiffOn ℝ ∞ a U from fun y hy=>(sub hy).1.contDiffWithinAt).congr
      (fun y h=>(sub h).2.fderiv)
  exact ⟨T,(show ∀ᶠ y in 𝓝 z,y∈U from op.mem_nhds mem).mono fun y h=>⟨sT.contDiffAt (op.mem_nhds h),(sub h).2⟩⟩

/-- Integrating the first form gives a genuine preliminary coordinate t.
The other readings are the original coframe frozen at the mark. Their
pullbacks there form the identity coframe in the new chart. -/
theorem preliminary_leaf_chart {a : Fin 3 → LeafForm} {z : V}
    (sm : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ ∞ (a i) y)
    (pos : 0<(Matrix.of (fun i j=>a i z (basisVector j)) : Mat).det)
    (closed : ∀ᶠ y in 𝓝 z,∀ A B,leafExterior (a 0) y A B=0) :
    ∃ c : Chart,placed c c.base.coords=z ∧
      (∀ i A,leafPull (placed c) (a i) c.base.coords A=A i) ∧
      ∀ᶠ y in 𝓝 c.base.coords,∀ A,leafPull (placed c) (a 0) y A=A 0 := by
  obtain ⟨T,dT⟩:=smooth_leaf_primitive (sm.mono fun _ h=>h 0) closed
  let f:=fun y : V=>(![T y,a 1 z y,a 2 z y] : V)
  let L:=fun y : V=>ContinuousLinearMap.pi (![a 0 y,a 1 z,a 2 z] : Fin 3 → V →L[ℝ] ℝ)
  have sf : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ f y := by
    filter_upwards [dT] with y h
    apply contDiffAt_pi.mpr;intro i;fin_cases i
    exact h.1
    exact (a 1 z).contDiff.contDiffAt
    exact (a 2 z).contDiff.contDiffAt
  have df : ∀ᶠ y in 𝓝 z,HasFDerivAt f (L y) y := by
    filter_upwards [dT] with y h
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    exact h.2
    exact (a 1 z).hasFDerivAt
    exact (a 2 z).hasFDerivAt
  have mat : jac f z=Matrix.of (fun i j=>a i z (basisVector j)) := by
    ext i j;unfold jac;rw [df.self_of_nhds.fderiv];fin_cases i <;> rfl
  obtain ⟨c,cz,_,inv⟩:=inverse_leaf_readings sf (mat ▸ pos)
  have lim : Tendsto (placed c) (𝓝 c.base.coords) (𝓝 z) := cz ▸ (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt.tendsto
  have eq:=inv.self_of_nhds;rw [cz,df.self_of_nhds.fderiv] at eq
  refine ⟨c,cz,?_,?_⟩
  · intro i A
    change a i (placed c c.base.coords) _=_
    rw [cz];fin_cases i;exact congrFun (eq A) 0;exact congrFun (eq A) 1;exact congrFun (eq A) 2
  filter_upwards [inv,lim.eventually df] with y h d
  intro A;rw [d.fderiv] at h;exact congrFun (h A) 0
end
end Ericksen.OneTwist
