import Ericksen.RepeatedSpectrumEquivalence
import Ericksen.NeoHookeanPencil

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- Cartesian Laplacian of each placed component, with reference indices
contracted before the pressure is pulled back. -/
def placementLaplacian (F : V→V) (x : V) : V :=
  fun i=>∑ j : Fin 3,partialD j (fun q=>partialD j (fun z=>F z i) q) x

/-- A pressure balancing a smooth stress on a physical open germ is
smooth throughout a possibly smaller germ. Only differentiability of
the prescribed pressure occurs in the equilibrium input. -/
theorem pressure_regular_of_stress {T : V→Mat} {p : V→ℝ} {x : V}
    (reg : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ ∞ (fun z=>T z i j) y)
    (bal : pressureBalances T p x) : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ p y := by
  have primitive:=(pressure_iff_primitive T p x).mp bal
  filter_upwards [reg,primitive.eventually_nhds] with y s pr
  apply smooth_of_measured_derivative pr
  change ContDiffAt ℝ ∞ (fun z=>∑ i,divergence T z i • (ContinuousLinearMap.proj i : V→L[ℝ]ℝ)) y
  apply ContDiffAt.sum;intro i _
  apply ContDiffAt.smul _ contDiffAt_const
  exact ContDiffAt.sum (s:=Finset.univ) fun j _=>((s i j).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

/-- The material pressure gradient is the transpose of the actual
placement Jacobian applied to the componentwise material Laplacian. -/
theorem pulled_pressure_laplacian (c : Chart) (p : V→ℝ) (iso : isochoric c)
    (bal : pressureBalances (spatialB c) p (placed c c.base.coords)) :
    let F:=placed c;let P:=p ∘ F
    ∀ᶠ y in 𝓝 c.base.coords,ContDiffAt ℝ ∞ P y ∧ (chartJac F y).det=1 ∧
      (fun i=>partialD i P y)=(chartJac F y).transpose.mulVec (placementLaplacian F y) := by
  intro F P
  obtain ⟨U,op,base,sub,vol⟩:=iso
  obtain ⟨W,ow,bw,_,forces⟩:=pressure_pullback c _ _ bal
  have lim : Tendsto F (𝓝 c.base.coords) (𝓝 (F c.base.coords)):=(c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  have cp :=pressure_regular_of_stress (Filter.mem_of_superset (c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)) fun y h i j=>(strain_entries_smooth c y h i j).1) bal
  filter_upwards [op.mem_nhds base,ow.mem_nhds bw,lim.eventually cp] with y hu hw pReg
  have sf : ContDiffAt ℝ ∞ F y:=c.smooth.contDiffAt (c.openSource.mem_nhds (sub hu))
  have mat : chartJac F y=gradient c.place y:=chartJac_eq (sf.differentiableAt (by simp))
  have lap : placementLaplacian F y=divergence (spatialB c) (F y):=funext fun i=>placement_laplacian c (sub hu) (Filter.mem_of_superset (op.mem_nhds hu) vol) i
  refine ⟨pReg.comp _ sf,mat ▸ vol y hu,?_⟩
  funext i
  rw [lap,mat];change fderiv ℝ P y (basisVector i)=_
  have measure : fderiv ℝ P y (basisVector i)=_ := (forces y hw).2 (basisVector i)
  rw [measure]
  simp [dot,Matrix.mulVec,dotProduct,basisVector,Finset.sum_comm]
  rfl

/-- Reference-coordinate neo-Hookean equilibrium and unit determinant
for the actual pulled-back pressure on one physical germ. -/
theorem reference_neo_hookean_pressure (c : Chart) (p : V→ℝ) (iso : isochoric c)
    (bal : pressureBalances (spatialB c) p (placed c c.base.coords)) :
    let F:=placed c;let P:=p ∘ F
    ∀ᶠ y in 𝓝 c.base.coords,ContDiffAt ℝ 2 P y ∧ (chartJac F y).det=1 ∧
      ∀ i : Fin 3,(∑ j : Fin 3,partialD j (fun q=>partialD j (fun z=>F z i) q) y)=
        ((chartJac F y).adjugate.transpose.mulVec (fun j=>partialD j P y)) i := by
  intro F P
  filter_upwards [pulled_pressure_laplacian c p iso bal] with y ⟨s,h,d⟩
  refine ⟨s.of_le (by decide),h,?_⟩
  change ∀ i,placementLaplacian F y i=_
  rw [d,mulVec_mulVec,←transpose_mul,mul_adjugate,h,one_smul,transpose_one,one_mulVec]
  exact fun _=>rfl

/-- Universal equilibrium supplies the one neo-Hookean pressure used by
the B.18 system, without prescribing the pressure as data. -/
theorem physical_neo_hookean_pressure (c : Chart) (inc : incompressible c) :
    ∃ p : V→ℝ, pressureBalances (spatialB c) p (placed c c.base.coords) ∧
      ∀ᶠ y in 𝓝 c.base.coords,ContDiffAt ℝ 2 (p ∘ placed c) y ∧ (chartJac (placed c) y).det=1 ∧
        placementLaplacian (placed c) y=(chartJac (placed c) y).adjugate.transpose.mulVec (fun j=>partialD j (p ∘ placed c) y) := by
  obtain ⟨p,_,bal,_⟩:=Spectrum.linear_pressures c inc
  exact ⟨p,bal,(reference_neo_hookean_pressure c p inc.1 bal).mono fun _ h=>⟨h.1,h.2.1,funext h.2.2⟩⟩

end
end Ericksen.Variable
