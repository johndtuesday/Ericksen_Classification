import AppendixJ.FlagCurve

namespace Ericksen.AppendixJ
open MvPolynomial Algebra
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- In a domain of transcendence degree at most one, a nonzero
prime cannot leave a transcendental residue. Use the one-element
version of the prime-chain argument from the main project. -/
theorem scalar_residue_of_curve {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (low : trdeg ℂ R ≤ 1) (I : Ideal R) [I.IsPrime] (ne : I ≠ ⊥) (y : R) :
    ∃ c : ℂ, algebraMap ℂ (R ⧸ I) c = Ideal.Quotient.mk I y := by
  let f := Ideal.Quotient.mkₐ ℂ I
  let v := fun _ : Unit => y
  by_cases alg : IsAlgebraic ℂ (f y)
  · obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := integralClosure ℂ (R ⧸ I))).2 ⟨f y,alg.isIntegral⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  have ind : AlgebraicIndependent ℂ (f ∘ v) := algebraicIndependent_unique_type_iff.mpr alg
  obtain ⟨z,hz,nz⟩ := SetLike.exists_of_lt (show (⊥ : Ideal R) < I from bot_lt_iff_ne_bot.mpr ne)
  have z0 : z ≠ 0 := nz
  have kill : f z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have extn : AlgebraicIndependent ℂ (fun i : Option Unit => i.elim z v) := by
    apply ((ind.of_comp f).option_iff_transcendental z).mpr
    intro bad
    obtain ⟨a,_,b,nb,e⟩ := bad.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero z0)
    have zero : f (b : R) = 0 := by rw [← show z*a = (b : R) from e,map_mul,kill,zero_mul]
    have inj : Set.InjOn f (Algebra.adjoin ℂ (Set.range v)) := by
      have inc : Algebra.adjoin ℂ (Set.range v) ≤ (aeval v : MvPolynomial Unit ℂ →ₐ[ℂ] R).range := by
        apply Algebra.adjoin_le
        rintro _ ⟨i,rfl⟩
        exact ⟨X i,aeval_X v i⟩
      have eq : aeval (f ∘ v) = f.comp (aeval v) := by ext; simp
      intro p hp q hq h
      obtain ⟨p,rfl⟩ := inc hp
      obtain ⟨q,rfl⟩ := inc hq
      exact congrArg (aeval v) (ind (by rw [eq]; exact h))
    exact nb (Subtype.ext (inj b.property (zero_mem _) (zero.trans (map_zero f).symm)))
  have h := extn.cardinalMk_le_trdeg.trans low
  simp at h

theorem curve_krull_bound {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (low : trdeg ℂ R ≤ 1) : ringKrullDim R ≤ 1 := by
  have h : Ring.KrullDimLE 1 R := by
    apply Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
    intro I ne hi
    obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal I hi.ne_top
    have e : J ≤ I := by
      intro y hy
      obtain ⟨c,hc⟩ := scalar_residue_of_curve low I ne y
      have z : algebraMap ℂ (R ⧸ J) c = 0 := by
        change Ideal.Quotient.factor le (algebraMap ℂ (R ⧸ I) c) = 0
        rw [hc,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
        exact hy
      have cz : c = 0 := (algebraMap ℂ (R ⧸ J)).injective (z.trans (map_zero _).symm)
      rw [cz,map_zero] at hc
      exact Ideal.Quotient.eq_zero_iff_mem.mp hc.symm
    exact le_antisymm le e ▸ hJ
  simpa using (Order.krullDimLE_iff 1 (PrimeSpectrum R)).mp h

local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P}
  {B : Matrix (Fin 17) (Fin 3) P} (G : GenericSlice K Z) (A : ConeDifferential Z B)

theorem GenericSlice.charts_of_curve (gen : PolynomialFractions G.φ) (one : A.dim = 1) :
    G.CurveCharts := by
  intro y
  haveI : (RingHom.ker (G.localMap y.q)).IsPrime := RingHom.ker_isPrime _
  apply curve_krull_bound
  rw [chart_quotient_trdeg G y.slice A gen,one,Nat.cast_one]

end Ericksen.AppendixJ
