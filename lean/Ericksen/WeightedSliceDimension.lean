import Ericksen.AffineDimensionComparison
import Ericksen.PositiveProjectiveCharts
import Ericksen.PhysicalWeightedOrbit

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Frame Phase Meridian Compatibility MvPolynomial

/-- Fixed-spectrum compatible complex states whose entire weighted
line also satisfies the actual Appendix G ideal. -/
def compatibleStateCone (d : V) : Set (Fin 17 → ℂ) :=
  {x | ∀ a : ℂ,(fun i => a^(weight i)*x i)∈zeroLocus (paperIdeal d)}

/-- A nonzero signed section of this compatible cone in the specified pivot. -/
def compatibleSignedSection (d : V) (j : Fin 17) (c : ℂ) :=
  {x ∈ compatibleStateCone d | x j=c}

private abbrev R := MvPolynomial (Fin 17) ℂ

private def orbitSub {A : Type} [CommRing A] [Algebra ℂ A] (x : Fin 17 → A) :
    R →ₐ[ℂ] Polynomial A := aeval (fun i => Polynomial.X^(weight i)*Polynomial.C (x i))

private theorem orbit_map {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x : Fin 17 → A) (p : R) :
    (orbitSub x p).map f.toRingHom=orbitSub (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [orbitSub,Polynomial.algebraMap_apply]
  | add p q h g => simp only [map_add,Polynomial.map_add,h,g]
  | mul_X p i h => simp only [map_mul,Polynomial.map_mul,h]; congr 1; simp [orbitSub]

private theorem orbit_eval {A : Type} [CommRing A] [Algebra ℂ A] (x : Fin 17 → A) (t : A) (p : R) :
    (orbitSub x p).eval t=aeval (fun i => t^(weight i)*x i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [orbitSub,Polynomial.algebraMap_apply]
  | add p q h g => simp only [map_add,Polynomial.eval_add,h,g]
  | mul_X p i h => simp only [map_mul,Polynomial.eval_mul,h]; congr 1; simp [orbitSub]; exact mul_comm _ _

private theorem cone_scale {d : V} {x : Fin 17 → ℂ} (hx : x∈compatibleStateCone d) (a : ℂ) :
    (fun i => a^(weight i)*x i)∈compatibleStateCone d := by
  intro b; simpa [mul_pow,mul_assoc] using hx (b*a)

private theorem orbit_zero {d : V} {I : Ideal R} (sub : vanishingIdeal (compatibleStateCone d)≤I)
    {p : R} (hp : p∈vanishingIdeal (compatibleStateCone d)) :
    orbitSub (fun i => Ideal.Quotient.mk I (X i)) p=0 := by
  change orbitSub (fun i => (Ideal.Quotient.mkₐ ℂ I) (X i)) p=0
  rw [←orbit_map (Ideal.Quotient.mkₐ ℂ I) X]
  ext n
  rw [Polynomial.coeff_map,Polynomial.coeff_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply sub
  intro x hx
  have z : (orbitSub (X : Fin 17 → R) p).map (aeval (R:=ℂ) x).toRingHom=0 := by
    rw [orbit_map]; apply Polynomial.funext; intro a
    rw [orbit_eval,Polynomial.eval_zero]
    simpa using hp _ (cone_scale hx a)
  have hz := congrArg (fun f : Polynomial ℂ => f.coeff n) z
  simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using hz

/-- A nonzero pivot level avoids every irreducible component of the
compatible complex cone, including at singular or reducible spectra. -/
theorem signed_level_avoids_component (d : V) (j : Fin 17) (c : ℂ) (nz : c≠0)
    {I : Ideal (MvPolynomial (Fin 17) ℂ)} (component : I∈(vanishingIdeal (compatibleStateCone d)).minimalPrimes) :
    X j-C c∉I := by
  letI := component.1.1
  let H := orbitSub (fun i => Ideal.Quotient.mk I (X i))
  have low : vanishingIdeal (compatibleStateCone d)≤RingHom.ker H.toRingHom :=
    fun _ h => orbit_zero component.1.2 h
  have high : RingHom.ker H.toRingHom≤I := by
    intro p hp
    have eq := orbit_eval (fun i => Ideal.Quotient.mk I (X i)) 1 p
    change H p=0 at hp
    have one : aeval (fun i => Ideal.Quotient.mk I (X i))=Ideal.Quotient.mkₐ ℂ I := by ext; simp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [H,hp,one] using eq.symm
  have eq := le_antisymm high (component.2 ⟨RingHom.ker_isPrime _,low⟩ high)
  intro hit
  rw [←eq] at hit
  change H (X j-C c)=0 at hit
  have val := congrArg (Polynomial.eval (0:R ⧸ I)) hit
  have z : algebraMap ℂ (R ⧸ I) c=0 := by
    simpa [H,orbitSub,Polynomial.algebraMap_apply,zero_pow (state_weight_pos j).ne'] using val
  exact nz ((algebraMap ℂ (R ⧸ I)).injective (by simpa using z))

/-- Under the archived fixed-spectrum dimension bound the complex closure
of any subset of a nonzero signed pivot section has Krull dimension at most two. -/
theorem signed_section_dimension_upper (d : V) (bound : DimensionBound d) (j : Fin 17) {c : ℂ} (nz : c≠0)
    (W : Set (Fin 17 → ℂ)) (sub : W⊆compatibleSignedSection d j c) :
    ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ vanishingIdeal W)≤2 := by
  let J := vanishingIdeal (compatibleStateCone d)
  have pj : paperIdeal d≤J := by
    intro p hp x hx
    simpa using hx 1 p hp
  have dim : ringKrullDim (R ⧸ J)≤3 := by
    apply dimension_of_component_trdeg (K:=ℂ) J 3
    intro I h
    let le := pj.trans h.1.2
    let g : (R ⧸ paperIdeal d) →ₐ[ℂ] (R ⧸ I) := ⟨Ideal.Quotient.factor le,fun _ => rfl⟩
    exact (trdeg_le_of_surjective g (Ideal.Quotient.factor_surjective le)).trans bound
  apply dimension_cut_of_avoiding_minimal J (vanishingIdeal W) (fun _ hp x hx => hp x (sub hx).1) (X j-C c) _ (fun I m => signed_level_avoids_component d j c nz m) 2 dim
  intro x hx; simp [(sub hx).2]

end
end Ericksen.Plane
