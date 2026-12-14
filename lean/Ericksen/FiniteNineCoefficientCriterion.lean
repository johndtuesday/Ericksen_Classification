import Ericksen.PhysicalTableEight
import Ericksen.MonomialJetSeparation
import Ericksen.FiniteSixPressures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- A C³ energy admits a local pressure precisely when its actual
nine-jet annihilates the nine coefficient vectors throughout a germ. -/
theorem pressure_iff_nine_contraction {B : V→Mat} {W : Pair→ℝ} {x : V}
    (b : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y)
    (w : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 3 W (tracePair (B y))) :
    (∃ p,pressureBalances (strainElastic B W) p x) ↔
      ∀ᶠ y in 𝓝 x,(∑ i,nineEnergyJet W i (tracePair (B y)) • physicalCurlCoefficients B y i)=0 := by
  rw [local_pressure_iff_zero_curl ((b.and w).mono fun _ h=>(finite_force_regular h.1 h.2).2)]
  apply Filter.eventually_congr
  filter_upwards [b,w] with y by' wy
  rw [physical_table_eight_curl by' wy,smul_eq_zero];norm_num

/-- The nine uncentered monomial pressures imply, and are implied by,
the simultaneous vanishing of all nine physical Table 8 coefficients.
There is one common neighborhood even though the nine pressures can differ. -/
theorem nine_monomials_iff_coefficients {B : V→Mat} {x : V}
    (b : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) :
    (∀ k : Fin 9,∃ p,pressureBalances (strainElastic B
      (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p x) ↔
      ∀ᶠ y in 𝓝 x,∀ i,physicalCurlCoefficients B y i=0 := by
  have reg (m n : ℕ) : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 3 (invariantMonomial m n) (tracePair (B y)) :=
    Filter.Eventually.of_forall fun _=>(invariant_monomial_smooth m n).contDiffAt.of_le (by decide)
  constructor
  · intro tests
    have all:=eventually_all.mpr fun k=>(pressure_iff_nine_contraction b (reg _ _)).mp (tests k)
    exact all.mono fun y h=>monomial_jets_separate _ _ h
  · intro zero k
    apply (pressure_iff_nine_contraction b (reg _ _)).mpr
    filter_upwards [zero] with y h;simp [h]

/-- The component regularity for a C³ placement needed by Table 8
holds on a full current neighborhood of the image point. -/
theorem finite_strain_two_germ {e : PartialHomeomorph V V} {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) (volume : (chartJac e x).det≠0) :
    ∀ᶠ y in 𝓝 (e x),∀ i j,ContDiffAt ℝ 2 (fun z=>finiteSpatialStrain e z i j) y :=
  eventually_all.mpr fun i=>eventually_all.mpr fun j=>(finite_strain_two e hx sf volume i j).eventually (by decide)

/-- Lemma 9.3 at physical finite regularity. Unit volume and zero values
of the nine displayed coefficients on one spatial germ characterize all
C³ constitutive energies, each on its own open domain. -/
theorem finite_universal_iff_table_eight (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) :
    finiteUniversal e x ↔ (∀ᶠ z in 𝓝 x,(chartJac e z).det=1) ∧
      ∀ᶠ y in 𝓝 (e x),∀ i,physicalCurlCoefficients (finiteSpatialStrain e) y i=0 := by
  constructor
  · intro all
    refine ⟨all.1,(nine_monomials_iff_coefficients (finite_strain_two_germ hx sf (all.1.self_of_nhds ▸ one_ne_zero))).mp ?_⟩
    intro k;exact all.2 univ _ isOpen_univ (mem_univ _) ((invariant_monomial_smooth _ _).of_le (by decide)).contDiffOn
  · rintro ⟨vol,zero⟩
    refine ⟨vol,?_⟩
    intro Ω W op value sm
    have b:=finite_strain_two_germ hx sf (vol.self_of_nhds ▸ one_ne_zero)
    have di:=(strain_adjugate_invariants_two b.self_of_nhds).2
    have w : ∀ᶠ y in 𝓝 (e x),ContDiffAt ℝ 3 W (tracePair (finiteSpatialStrain e y)) :=
      (di.continuousAt.tendsto.eventually (op.mem_nhds value)).mono fun _ h=>sm.contDiffAt (op.mem_nhds h)
    apply (pressure_iff_nine_contraction b w).mpr
    filter_upwards [zero] with y h;simp [h]

/-- The nine monomial experiments characterize universal equilibrium
directly on the finite-regularity placement. No PDE regularity input is
used for either the nine tests or their coefficient-vector formulation. -/
theorem finite_universal_iff_nine_monomials (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source)
    (sf : ContDiffAt ℝ 3 (e : V→V) x) :
    finiteUniversal e x ↔ (∀ᶠ z in 𝓝 x,(chartJac e z).det=1) ∧
      ∀ k : Fin 9,∃ p,pressureBalances (strainElastic (finiteSpatialStrain e)
        (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p (e x) := by
  rw [finite_universal_iff_table_eight e hx sf]
  constructor <;> rintro ⟨vol,h⟩
  · exact ⟨vol,(nine_monomials_iff_coefficients (finite_strain_two_germ hx sf (vol.self_of_nhds ▸ one_ne_zero))).mpr h⟩
  · exact ⟨vol,(nine_monomials_iff_coefficients (finite_strain_two_germ hx sf (vol.self_of_nhds ▸ one_ne_zero))).mp h⟩

end
end Ericksen.Variable
