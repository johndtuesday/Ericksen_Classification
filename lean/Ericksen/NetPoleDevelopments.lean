import Ericksen.NetPoleLeafSlice
import Ericksen.NetPoleParallelLapse
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A flat coordinate chart on the specified fixed leaf with the original lapse
as first coordinate. The third coordinate is passive and fixed. The first two
coordinate differentials pull one constant binary metric back to the leaf metric.
The chart is a genuine local smooth diffeomorphism through the specified mark. -/
def netAffineLeafDevelopment (L : Fin 3 → V → ℝ) (t : V) (n i j : Fin 3) (z : V) : Prop :=
  ∃ C : Chart,∃ g₀ g₁ g₂ : ℝ,C.base.coords=0 ∧ g₀*g₂-g₁^2≠0 ∧
    (∀ x,placed C x 0=netLapse L n (netSliceMap z i j x) ∧ placed C x 2=x 2) ∧
    ∀ᶠ x in 𝓝 (0:V),∀ v : V,
      let y:=netSliceMap z i j x
      let u:=fderiv ℝ (placed C) x v
      (netLapse L i y*v 0)^2/t i+(netLapse L j y*v 1)^2/t j =
        g₀*(u 0)^2+2*g₁*u 0*u 1+g₂*(u 1)^2

/-- Integrating a closed second coordinate form produces the smooth local
development whenever the two actual covectors have positive determinant and
give the stated constant pullback metric. -/
theorem net_leaf_develop_of_companion {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {z : V}
    (A B : V → ℝ) (a b c : ℝ) (nd : a*c-b^2≠0)
    (reg : ∀ᶠ y in 𝓝 z,∀ k,ContDiffAt ℝ ∞ (L k) y)
    (closed : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ A y ∧ ContDiffAt ℝ ∞ B y ∧ pd i B y=pd j A y)
    (orientation : 0<netLapse L i z*netLapseForm L n i z*B z-netLapse L j z*netLapseForm L n j z*A z)
    (metric : ∀ᶠ x in 𝓝 (0:V),let y:=netSliceMap z i j x; ∀ u v : ℝ,
      let h:=netLapse L i y*netLapseForm L n i y*u+netLapse L j y*netLapseForm L n j y*v
      let k:=A y*u+B y*v
      (netLapse L i y*u)^2/t i+(netLapse L j y*v)^2/t j=a*h^2+2*b*h*k+c*k^2) :
    netAffineLeafDevelopment L t n i j z := by
  let Y := netSliceMap z i j
  have zy : Y 0=z := by simp [Y,netSliceMap]
  have lim : Tendsto Y (𝓝 0) (𝓝 z) := zy ▸ (net_slice_deriv z i j 0).continuousAt.tendsto
  obtain ⟨ψ,prim⟩ := net_slice_primitive z i j A B closed
  let X := fun x : V => (![netLapse L n (Y x),ψ x,x 2] : V)
  have data := prim.and (lim.eventually reg)
  have sm : ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ X x := by
    filter_upwards [data] with x h
    apply contDiffAt_pi.mpr; intro k; fin_cases k
    exact net_slice_smooth z i j x (h.2 n).exp
    exact h.1.1
    exact (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).contDiff.contDiffAt
  have rows : ∀ᶠ x in 𝓝 (0:V),∀ v : V, fderiv ℝ X x v =
      ![netLapse L i (Y x)*netLapseForm L n i (Y x)*v 0+netLapse L j (Y x)*netLapseForm L n j (Y x)*v 1,
        A (Y x)*v 0+B (Y x)*v 1,v 2] := by
    filter_upwards [data] with x h
    have hl := ((h.2 n).exp.differentiableAt (by decide)).hasFDerivAt
    have h₀ : HasFDerivAt (netLapse L n ∘ Y) _ x := hl.comp x (net_slice_deriv z i j x)
    let M := ContinuousLinearMap.pi (![ (fderiv ℝ (netLapse L n) (Y x)).comp (netSliceLinear i j),
      axisForm ![A (Y x),B (Y x),0],ContinuousLinearMap.proj 2] : Fin 3 → V →L[ℝ] ℝ)
    have dX : HasFDerivAt X M x := by
      apply hasFDerivAt_pi.mpr; intro k; fin_cases k
      exact h₀
      exact h.1.2
      exact (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ).hasFDerivAt
    intro v
    rw [dX.fderiv]; funext k; fin_cases k
    · change (fderiv ℝ (netLapse L n) (Y x)) (netSliceLinear i j v)=netLapse L i (Y x)*netLapseForm L n i (Y x)*v 0+netLapse L j (Y x)*netLapseForm L n j (Y x)*v 1
      simp only [netSliceLinear,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply,map_add,map_smul,smul_eq_mul,Matrix.cons_val]
      change v 0*pd i (netLapse L n) (Y x)+v 1*pd j (netLapse L n) (Y x)=_
      rw [net_pd_from_frame L i,net_pd_from_frame L j]; dsimp only [netLapseForm]; ring
    · change axisForm _ v=A (Y x)*v 0+B (Y x)*v 1
      simp [axisForm_apply,dot,Fin.sum_univ_three]
    · rfl
  have orient : 0<(jac X 0).det := by
    have m : jac X 0= !![netLapse L i z*netLapseForm L n i z,netLapse L j z*netLapseForm L n j z,0;
      A z,B z,0;0,0,1] := by
      ext u v; rw [jac,rows.self_of_nhds,zy]
      fin_cases u <;> fin_cases v <;> simp [basisVector]
    simpa [m,Matrix.det_fin_three] using orientation
  obtain ⟨C,mark,placedX⟩ := chart_of_positive_reading sm orient
  refine ⟨C,a,b,c,mark,nd,fun x=>by rw [placedX]; exact ⟨rfl,rfl⟩,?_⟩
  filter_upwards [rows,metric] with x h hx
  intro v; simp only [placedX,h,Matrix.cons_val]
  exact hx (v 0) (v 1)
end
end Ericksen.OneTwist
