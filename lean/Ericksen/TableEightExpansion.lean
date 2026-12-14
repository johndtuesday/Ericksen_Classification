import Ericksen.FiveConstitutiveForces
import Ericksen.DirectorCurlIdentities

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The nine spatial vectors in Table 8. The five input fields use
the signed order of (9.2); a and b are the two invariant gradients. -/
def nineCurlVectors (F : Fin 5→V→V) (a b : V) (y : V) : Fin 9→V :=
  let d:=fun i=>Ericksen.Variable.directorCurl (F i) y
  let A:=fun i=>crossProduct a (F i y)
  let B:=fun i=>crossProduct b (F i y)
  ![d 0,d 1,A 0+d 2,B 0+A 1+d 3,B 1+d 4,A 2,B 2+A 3,B 3+A 4,B 4]

/-- Curl distributes over a finite sum of differentiable spatial vector
fields, with the actual Cartesian orientation. -/
theorem cartesian_curl_sum {n : ℕ} {f : Fin n→V→V} {y : V} (df : ∀ i,DifferentiableAt ℝ (f i) y) :
    Ericksen.Variable.directorCurl (fun z=>∑ i,f i z) y=∑ i,Ericksen.Variable.directorCurl (f i) y := by
  ext j;fin_cases j <;>
    simp [Ericksen.Variable.directorCurl,jac,fderiv_sum (fun i _=>df i),ContinuousLinearMap.sum_apply,
      Finset.sum_apply,Finset.sum_sub_distrib]

/-- Curl of one weighted spatial field, expressed in the same Fréchet
Jacobian convention used in the work form. -/
theorem cartesian_curl_weight {a : V→ℝ} {f : V→V} {y : V} (da : DifferentiableAt ℝ a y)
    (df : DifferentiableAt ℝ f y) :
    Ericksen.Variable.directorCurl (fun z=>a z • f z) y =
      crossProduct (invariantGradient a y) (f y)+a y • Ericksen.Variable.directorCurl f y := by
  have eq {v : V→V} (dv : DifferentiableAt ℝ v y) :
      Ericksen.Plane.Dilation.directorCurl v y=Ericksen.Variable.directorCurl v y := by
    unfold Ericksen.Plane.Dilation.directorCurl;rw [chartJac_eq dv];rfl
  rw [←eq (da.smul df),←eq df]
  exact director_curl_smul a f da df

/-- Collect the product rule into the two first, three second, and four
third energy derivatives. This is the finite vector algebra of Table 8. -/
theorem collect_nine_curls (F : Fin 5→V→V) (a b : V) (y : V) (J : Fin 9→ℝ) :
    (∑ k : Fin 5,(crossProduct (J (![2,3,5,6,7] k) • a + J (![3,4,6,7,8] k) • b) (F k y) +
        J (k.castLE (by decide)) • Ericksen.Variable.directorCurl (F k) y)) =
      ∑ i : Fin 9,J i • nineCurlVectors F a b y i := by
  ext j
  simp [Fin.sum_univ_succ,nineCurlVectors,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases j <;> simp [cross_apply] <;> ring

/-- Full Table 8 expansion for an arbitrary C³ energy at the measured
strain, assuming C² spatial tensor and invariant data at the point. -/
theorem table_eight_expansion {T S : V→Mat} {I : V→Pair} {W : Pair→ℝ} {y : V}
    (t : ∀ i j,ContDiffAt ℝ 2 (fun z=>T z i j) y)
    (s : ∀ i j,ContDiffAt ℝ 2 (fun z=>S z i j) y) (di : ContDiffAt ℝ 2 I y)
    (sw : ContDiffAt ℝ 3 W (I y)) :
    Ericksen.Variable.directorCurl (divergence (constitutiveHalfStress T S I W)) y =
      ∑ i : Fin 9,nineEnergyJet W i (I y) • nineCurlVectors (fiveForceFields T S I)
        (invariantGradient (fun z=>I z 0) y) (invariantGradient (fun z=>I z 1) y) y i := by
  let F:=fiveForceFields T S I
  let J:=nineEnergyJet W
  let w:=fun (k : Fin 5)=>J (k.castLE (by decide)) ∘ I
  have d (k : Fin 5) : DifferentiableAt ℝ (J (k.castLE (by decide))) (I y) := by
    have one (i : Fin 2):=energy_partial_regular (n:=2) sw i
    have two (i j : Fin 2):=energy_partial_regular (n:=1) (one i) j
    fin_cases k <;> first | exact (one _).differentiableAt (by decide) | exact (two _ _).differentiableAt le_rfl
  have ds (k : Fin 5):= (five_force_fields_one t s di k).differentiableAt le_rfl
  have h : divergence (constitutiveHalfStress T S I W) =ᶠ[𝓝 y] fun z=>∑ k,w k z • F k z := by
    have near {A : V→Mat} (a : ∀ i j,ContDiffAt ℝ 2 (fun z=>A z i j) y) :
        ∀ᶠ u in 𝓝 y,∀ i j,DifferentiableAt ℝ (fun z=>A z i j) u :=
      eventually_all.mpr fun i=>eventually_all.mpr fun j=>((a i j).eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide)
    filter_upwards [near t,near s,di.eventually (by decide),di.continuousAt.tendsto.eventually (sw.eventually (by decide))] with z ta sa ia wa
    exact five_force_expansion ta sa (ia.differentiableAt (by decide)) (wa.of_le (by decide))
  have eq : Ericksen.Variable.directorCurl (divergence (constitutiveHalfStress T S I W)) y=
      Ericksen.Variable.directorCurl (fun z=>∑ k,w k z • F k z) y := by
    simp only [Ericksen.Variable.directorCurl,jac,h.fderiv_eq]
  rw [eq,cartesian_curl_sum (f:=fun k z=>w k z • F k z) (fun k=>((d k).comp y (di.differentiableAt (by decide))).smul (ds k))]
  apply Eq.trans _ (collect_nine_curls F _ _ y (fun i=>J i (I y)))
  apply Finset.sum_congr rfl;intro k _
  rw [cartesian_curl_weight ((d k).comp y (di.differentiableAt (by decide))) (ds k),
    strain_pair_chain (d k) (di.differentiableAt (by decide))]
  obtain ⟨l,r⟩:=five_weight_partials sw k
  rw [l,r];rfl

end
end Ericksen.Variable
