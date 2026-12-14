import Ericksen.NetDefectFiniteness
import Ericksen.NetDefectVertex
import Ericksen.AffineDimensionComparison
import Ericksen.RealRank
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Module finiteness over a family of readings bounds the transcendence
degree on each prime quotient. The readings themselves may satisfy relations. -/
theorem net_prime_reading_bound {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (surj : Function.Surjective f)
    (m : Fin 3 → A) (finiteMap : FiniteMeasurements (K:=ℂ) m) : Algebra.trdeg ℂ B ≤ 3 := by
  let S := Algebra.adjoin ℂ (range m)
  let T := Algebra.adjoin ℂ (range (f ∘ m))
  have incl : S ≤ T.comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin ⟨j,rfl⟩
  let φ := (f.comp S.val).codRestrict T (fun a => incl a.2)
  letI : Module.Finite S A := finiteMap
  letI : Algebra.IsIntegral T B := ⟨by
    intro b; obtain ⟨a,rfl⟩ := surj b
    exact IsIntegral.map_of_comp_eq φ.toRingHom f.toRingHom rfl (Algebra.IsIntegral.isIntegral (R:=S) a)⟩
  have bound := (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (range (f ∘ m))).trans
    (Cardinal.mk_range_le (f:=f ∘ m))
  simpa using bound

/-- The isolated central defect fibre bounds both Krull dimension and
transcendence degree of the full, possibly reducible, complex patch cone by three. -/
theorem net_defect_dimension {U : Set V} {S : V → Vec 9}
    (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0) :
    let I := vanishingIdeal (netPatchCone U S)
    ringKrullDim (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧ Algebra.trdeg ℂ (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 := by
  intro I
  have bound : ringKrullDim (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ (3 : WithBot ℕ∞) := by
    apply dimension_of_component_trdeg (K:=ℂ) I 3
    intro P minimal
    letI := minimal.1.1
    let f : (MvPolynomial (Fin 9) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin 9) ℂ ⧸ P) :=
      ⟨Ideal.Quotient.factor minimal.1.2,fun _ => rfl⟩
    exact net_prime_reading_bound f (Ideal.Quotient.factor_surjective minimal.1.2) _ (net_defect_finite onlyZero)
  exact ⟨bound,affine_ring_trdeg_bound _ 3 bound⟩

/-- A locally positive scaling of a nine-state physical chart has no injective
four-parameter strict derivative if the three defects isolate its cone vertex. -/
theorem net_scaled_rank_obstruction {U : Set V} {S : V → Vec 9}
    (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0)
    (y : (Fin 4 → ℝ) → V) (t : (Fin 4 → ℝ) → ℝ) (a : Fin 4 → ℝ)
    (patch : ∀ᶠ v in 𝓝 a, y v ∈ U ∧ 0<t v)
    (D : (Fin 4 → ℝ) →L[ℝ] (Fin 9 → ℝ))
    (hd : HasStrictFDerivAt (fun v j => t v^netStateWeight j*S (y v) j) D a) : ¬Function.Injective D := by
  intro inj
  let I := vanishingIdeal (netPatchCone U S)
  have van : ∀ᶠ v in 𝓝 a, ∀ Q ∈ I, eval (fun j => ((t v^netStateWeight j*S (y v) j : ℝ) : ℂ)) Q=0 :=
    patch.mono fun v h Q hQ => hQ _ (zeroLocus_vanishingIdeal_le _ (show _ ∈ netScaledImage U S from
      ⟨y v,h.1,t v,h.2,by push_cast; rfl⟩))
  have low := RealRank.dimension_of_injective_derivative I _ a D hd inj van
  exact (by norm_num : ¬(4:Cardinal)≤3) (low.trans (net_defect_dimension onlyZero).2)

/-- For an actual all-zero-twist germ of ordered simple positive spectrum,
one physical chart contains the mark and supports the transport, isolated defect
fibre, finite measurement map, both dimension bounds, and the real four-rank obstruction. -/
theorem physical_net_dimension {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (ord : 0 < netRatio (fun i => (d i)⁻¹))
    (zero : ∀ᶠ y in 𝓝 f.point, ∀ i, principalTwist f.axes i y=0) :
    ∃ F J L, physicalPrincipalNet f F J L ∧
      let ρ := netRatio (fun i => (d i)⁻¹)
      let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
      let S := netNineState e B
      ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
        let I := vanishingIdeal (netPatchCone U S)
        {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} = {0} ∧
        FiniteMeasurements (K:=ℂ) (fun i => Ideal.Quotient.mk I (netDefectMeasures i)) ∧
        ringKrullDim (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧ Algebra.trdeg ℂ (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧
        ∀ (y : (Fin 4 → ℝ) → V) (t : (Fin 4 → ℝ) → ℝ) (a : Fin 4 → ℝ),
          (∀ᶠ v in 𝓝 a, y v ∈ U ∧ 0<t v) → ∀ D : (Fin 4 → ℝ) →L[ℝ] (Fin 9 → ℝ),
          HasStrictFDerivAt (fun v j => t v^netStateWeight j*S (y v) j) D a → ¬Function.Injective D := by
  obtain ⟨F,J,L,net,_⟩ := physical_net_transport_patch f pos inj ord zero
  obtain ⟨U,op,mem,follow,vertex⟩ := physical_net_defect_vertex pos inj net ord
  refine ⟨F,J,L,net,U,op,mem,follow,vertex,?_⟩
  let ρ := netRatio (fun i => (d i)⁻¹)
  let S := netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
  have onlyZero (x : Fin 9 → ℂ) (hx : x ∈ netPatchCone U S) (hX : x 3+x 5=0)
      (hY : x 1+x 4=0) (hZ : x 0+x 2=0) : x=0 := by
    have mem : x ∈ {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} := ⟨hx,hX,hY,hZ⟩
    rwa [vertex,Set.mem_singleton_iff] at mem
  have dim := net_defect_dimension onlyZero
  exact ⟨net_defect_finite onlyZero,dim.1,dim.2,net_scaled_rank_obstruction onlyZero⟩
end
end Ericksen.OneTwist
