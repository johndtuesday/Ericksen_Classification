import Ericksen.NineMonomialCriterion
import Ericksen.DirectorCurlCalculus

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Partial derivative in one of the two constitutive coordinates. -/
def energyPartial (i : Fin 2) (W : Pair→ℝ) (q : Pair) : ℝ := fderiv ℝ W q (basisVector i)

/-- The nine independent energy derivatives in the order of Table 8.
Each entry is a scalar function on the invariant plane. -/
def nineEnergyJet (W : Pair→ℝ) : Fin 9→Pair→ℝ :=
  let S:=energyPartial 0 W
  let T:=energyPartial 1 W
  let SS:=energyPartial 0 S
  let ST:=energyPartial 1 S
  let TT:=energyPartial 1 T
  ![S,T,SS,ST,TT,energyPartial 0 SS,energyPartial 1 SS,energyPartial 1 ST,energyPartial 1 TT]

/-- A constitutive C³ germ gives a C² first partial at the same point. -/
theorem energy_partial_regular {W : Pair→ℝ} {q : Pair} {n : ℕ}
    (h : ContDiffAt ℝ (n+1 : ℕ) W q) (i : Fin 2) : ContDiffAt ℝ n (energyPartial i W) q :=
  (h.fderiv_right (m:=n) (by norm_cast)).clm_apply contDiffAt_const

/-- Equality of the two mixed derivatives in constitutive coordinates,
using C² regularity only at the point of evaluation. -/
theorem energy_partials_commute {W : Pair→ℝ} {q : Pair} (h : ContDiffAt ℝ 2 W q) (i j : Fin 2) :
    energyPartial i (energyPartial j W) q=energyPartial j (energyPartial i W) q := by
  have eval (a b : Fin 2) : energyPartial a (energyPartial b W) q=fderiv ℝ (fderiv ℝ W) q (basisVector a) (basisVector b) := by
    let L:=(ContinuousLinearMap.apply ℝ ℝ (basisVector b : Pair))
    change fderiv ℝ (L ∘ fderiv ℝ W) q (basisVector a)=_
    rw [fderiv_comp q L.differentiableAt ((h.fderiv_right (m:=1) (by decide)).differentiableAt le_rfl),L.fderiv]; rfl
  rw [eval,eval]
  exact h.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _

/-- The derivatives of the five weights in (9.2) select the indicated
entries of the nine-jet. Third-order equality follows by differentiating
the second-order Schwarz identity on its neighborhood. -/
theorem five_weight_partials {W : Pair→ℝ} {q : Pair} (h : ContDiffAt ℝ 3 W q) (k : Fin 5) :
    let J:=nineEnergyJet W
    let i : Fin 9:=k.castLE (by decide)
    energyPartial 0 (J i) q=J (![2,3,5,6,7] k) q ∧
      energyPartial 1 (J i) q=J (![3,4,6,7,8] k) q := by
  have swap:=energy_partials_commute (h.of_le (by decide)) 0 1
  have near : energyPartial 0 (energyPartial 1 W) =ᶠ[𝓝 q] energyPartial 1 (energyPartial 0 W) :=
    (h.eventually (by decide)).mono fun _ s=>energy_partials_commute (s.of_le (by decide)) _ _
  have third := DFunLike.congr_fun (near.fderiv_eq (𝕜:=ℝ)) (basisVector (1:Fin 2))
  have a:=energy_partials_commute (energy_partial_regular (n:=2) h 0) 0 1
  have b:=energy_partials_commute (energy_partial_regular (n:=2) h 1) 0 1
  fin_cases k
  · exact ⟨rfl,rfl⟩
  · exact ⟨swap,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨a,rfl⟩
  · exact ⟨b.trans third,rfl⟩

/-- Chain rule from the two constitutive coordinates to the three
spatial ones. Both gradients are evaluated in the same Cartesian frame. -/
theorem strain_pair_chain {H : Pair→ℝ} {I : V→Pair} {y : V} (dh : DifferentiableAt ℝ H (I y))
    (di : DifferentiableAt ℝ I y) :
    invariantGradient (H ∘ I) y=energyPartial 0 H (I y) • invariantGradient (fun z=>I z 0) y +
      energyPartial 1 H (I y) • invariantGradient (fun z=>I z 1) y := by
  have eval (u : Pair) : fderiv ℝ H (I y) u=energyPartial 0 H (I y)*u 0+energyPartial 1 H (I y)*u 1 := by
    have split : u=u 0 • basisVector 0+u 1 • basisVector 1 := by ext i;fin_cases i <;> simp [basisVector]
    conv_lhs => rw [split]
    simp [energyPartial,mul_comm]
  ext j
  change fderiv ℝ (H ∘ I) y (basisVector j)=_
  rw [fderiv_comp y dh di,ContinuousLinearMap.comp_apply,eval]
  have comp (k : Fin 2):=DFunLike.congr_fun ((hasFDerivAt_pi'.mp di.hasFDerivAt k).fderiv) (basisVector j)
  simp only [invariantGradient,pd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,comp]
  rfl

end
end Ericksen.Variable
