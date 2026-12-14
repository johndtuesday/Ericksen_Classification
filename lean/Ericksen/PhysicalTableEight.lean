import Ericksen.LocalCartesianCurlPressure

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The nine coefficient vectors of the actual left strain with its
measured invariants. Under unit volume its adjugate is the inverse ruler. -/
def physicalCurlCoefficients (B : V→Mat) (y : V) : Fin 9→V :=
  let I:=fun z=>tracePair (B z)
  nineCurlVectors (fiveForceFields B (fun z=>(B z).adjugate) I)
    (invariantGradient (fun z=>I z 0) y) (invariantGradient (fun z=>I z 1) y) y

/-- A C² left strain gives C² adjugate entries and invariant pair,
with no spectral separation or positivity assumption. -/
theorem strain_adjugate_invariants_two {B : V→Mat} {y : V}
    (b : ∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) :
    (∀ i j,ContDiffAt ℝ 2 (fun z=>(B z).adjugate i j) y) ∧
    ContDiffAt ℝ 2 (fun z=>tracePair (B z)) y := by
  have s (i j : Fin 3) : ContDiffAt ℝ 2 (fun z=>(B z).adjugate i j) y := by
    fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_three,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons] <;>
      repeat first | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.neg | apply ContDiffAt.mul | exact b _ _
  refine ⟨s,contDiffAt_pi.mpr ?_⟩
  intro i;fin_cases i
  · exact ContDiffAt.sum (s:=Finset.univ) fun j _=>b j j
  · exact ContDiffAt.sum (s:=Finset.univ) fun j _=>s j j

/-- The full constitutive stress has two continuous derivatives and
its divergence has one, at the finite regularity of the nine-test argument. -/
theorem finite_force_regular {B : V→Mat} {y : V} {W : Pair→ℝ}
    (b : ∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) (w : ContDiffAt ℝ 3 W (tracePair (B y))) :
    (∀ i j,ContDiffAt ℝ 2 (fun z=>strainElastic B W z i j) y) ∧
      ContDiffAt ℝ 1 (divergence (strainElastic B W)) y := by
  obtain ⟨s,inv⟩:=strain_adjugate_invariants_two b
  have weight (k : Fin 2) : ContDiffAt ℝ 2 (fun z=>2*energyPartial k W (tracePair (B z))) y :=
    contDiffAt_const.mul ((energy_partial_regular (n:=2) w k).comp (g:=energyPartial k W) y inv)
  have h (i j : Fin 3) : ContDiffAt ℝ 2 (fun z=>strainElastic B W z i j) y :=
    ((weight 0).mul (b i j)).sub ((weight 1).mul (s i j))
  exact ⟨h,contDiffAt_pi.mpr fun i=>ContDiffAt.sum fun j _=>((h i j).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const⟩

/-- Curl of the actual physical elastic force equals twice the Table 8
expansion. This identity holds without equilibrium and for an energy that
is only C³ at the currently measured invariant pair. -/
theorem physical_table_eight_curl {B : V→Mat} {y : V} {W : Pair→ℝ}
    (b : ∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) (w : ContDiffAt ℝ 3 W (tracePair (B y))) :
    Ericksen.Variable.directorCurl (divergence (strainElastic B W)) y =
      (2:ℝ) • ∑ i,nineEnergyJet W i (tracePair (B y)) • physicalCurlCoefficients B y i := by
  let S:=fun z=>(B z).adjugate
  let I:=fun z=>tracePair (B z)
  let T:=constitutiveHalfStress B S I W
  obtain ⟨s,si⟩:=strain_adjugate_invariants_two b
  have full : T=fun z=>(1/2:ℝ) • strainElastic B W z := by
    funext z; ext i j
    simp [T,constitutiveHalfStress,strainElastic,I,S,energyPartial,Matrix.sub_apply];ring
  have eq : divergence T =ᶠ[𝓝 y] fun z=>(1/2:ℝ) • divergence (strainElastic B W) z := by
    have r:=(finite_force_regular b w).1
    filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr fun j=>(r i j).eventually (by decide)] with z hz
    rw [full];exact constant_stress_force _ (fun i j=>(hz i j).differentiableAt (by decide))
  have scale : Ericksen.Variable.directorCurl (divergence T) y=
      (1/2:ℝ) • Ericksen.Variable.directorCurl (divergence (strainElastic B W)) y := by
    have a:=cartesian_curl_weight (a:=fun _=>(1/2:ℝ)) (differentiableAt_const _) ((finite_force_regular b w).2.differentiableAt le_rfl)
    have grad : invariantGradient (fun _=>(1/2:ℝ)) y=0 := by ext; simp [invariantGradient,pd]
    simp only [grad,map_zero,LinearMap.zero_apply,zero_add] at a
    convert a using 1
    simp only [Ericksen.Variable.directorCurl,jac,eq.fderiv_eq]
  have tab:=table_eight_expansion b s si w
  change Ericksen.Variable.directorCurl (divergence T) y=_ at tab
  unfold physicalCurlCoefficients;rw [←tab,scale,smul_smul];norm_num

end
end Ericksen.Variable
