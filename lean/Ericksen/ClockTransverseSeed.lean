import Ericksen.NormalLeafFlowData
namespace Ericksen.Repeated
open Set Metric Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A coordinate plane transverse to a vector with nonzero j-th component.
The swap sends the two free coordinates to the two retained physical axes. -/
def clockSeed (j : Fin 3) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i=>if i=j then 0 else ContinuousLinearMap.proj (Equiv.swap 0 j i)

/-- The seed kills parameter axis zero, has zero physical j-th component,
and retains both remaining parameter coordinates. -/
theorem clock_seed_readings (j : Fin 3) :
    clockSeed j (basisVector 0)=0 ∧ (∀ v,clockSeed j v j=0) ∧
      ∀ v : V, v 0=0 → clockSeed j v=0 → v=0 := by
  refine ⟨?_,?_,?_⟩
  · funext i;fin_cases j <;> fin_cases i <;> rfl
  · intro v;fin_cases j <;> rfl
  · intro v h0 h
    funext i
    fin_cases j <;> fin_cases i <;> first | exact h0 | exact congrFun h 0 | exact congrFun h 1 | exact congrFun h 2

/-- At the base point the corrected time and the transverse displacement
together have trivial kernel, for any clock covector. -/
theorem clock_seed_kernel {b : V} {j : Fin 3} (nonzero : b j≠0) (A : V→L[ℝ]ℝ) {v : V}
    (h : (v 0-A (clockSeed j v)) • b+clockSeed j v=0) : v=0 := by
  have e:=congrFun h j
  change (v 0-A (clockSeed j v))*b j+clockSeed j v j=0 at e
  rw [(clock_seed_readings j).2.1,add_zero] at e
  have rate:=(mul_eq_zero.mp e).resolve_right nonzero
  rw [rate,zero_smul,zero_add] at h
  rw [h,map_zero,sub_zero] at rate
  exact (clock_seed_readings j).2.2 v rate h

/-- Injectivity of the Cartesian derivative at a C¹ point persists on a
neighborhood in equal finite dimension. -/
theorem clock_chart_immersion {X : V→V} {z : V} (s : ContDiffAt ℝ 1 X z)
    (rank : Function.Injective (fderiv ℝ X z)) : ∀ᶠ y in 𝓝 z, Function.Injective (fderiv ℝ X y) := by
  obtain ⟨e,he⟩:=normal_immersion_invertible rank
  have n : range ((↑) : (V≃L[ℝ]V)→V→L[ℝ]V) ∈ 𝓝 (fderiv ℝ X z) := he ▸ e.nhds
  filter_upwards [(s.fderiv_right (m:=0) (by decide)).continuousAt.preimage_mem_nhds n] with y hy
  obtain ⟨f,h⟩:=hy
  rw [←h]
  exact f.injective

end
end Ericksen.Repeated
