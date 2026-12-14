import AppendixJ.LocalHeight

namespace Ericksen.AppendixJ
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Test local isolation on prime ideals; this criterion retains nonreduced cuts. -/
theorem radical_eq_closed_point (I : Ideal R) (through : I ≤ maximalIdeal R)
    (only : ∀ P : Ideal R, P.IsPrime → I ≤ P → P = maximalIdeal R) :
    I.radical = maximalIdeal R := by
  apply le_antisymm ((inferInstance : (maximalIdeal R).IsPrime).radical_le_iff.mpr through)
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun P ⟨inc, prime⟩ => (only P prime inc).ge

variable [IsNoetherianRing R]

/-- Exchange a system of parameters at the closed point for one fewer at a
prime immediately below it. A power of each remaining parameter is congruent
modulo the distinguished parameter to a new generator lying in that prime. -/
theorem cuts_at_predecessor (s : Finset R) (x : R) (member : x ∈ s)
    (isolated : (Ideal.span (s : Set R)).radical = maximalIdeal R)
    (P : Ideal R) [hP : P.IsPrime] (proper : P < maximalIdeal R)
    (cover : ∀ Q : Ideal R, Q.IsPrime → P < Q → Q = maximalIdeal R)
    (outside : x ∉ P) :
    ∃ t : Finset (Localization.AtPrime P), t.card < s.card ∧
      (Ideal.span (t : Set (Localization.AtPrime P))).radical =
        maximalIdeal (Localization.AtPrime P) := by
  classical
  have through : Ideal.span (s : Set R) ≤ maximalIdeal R := isolated ▸ Ideal.le_radical
  have hx : x ∈ maximalIdeal R := through (Ideal.subset_span member)
  have addParam : (P ⊔ Ideal.span {x}).radical = maximalIdeal R := by
    apply radical_eq_closed_point _ (sup_le proper.le ((Ideal.span_singleton_le_iff_mem _).mpr hx))
    intro Q prime inc
    exact cover Q prime (lt_of_le_of_ne (le_sup_left.trans inc) (fun eq =>
      outside (eq ▸ inc (Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)))))
  have exchange (y : R) (hy : y ∈ s.erase x) :
      ∃ w ∈ P, ∃ n : ℕ, y^n - w ∈ Ideal.span {x} := by
    have closed : y ∈ maximalIdeal R := through (Ideal.subset_span (Finset.mem_of_mem_erase hy))
    obtain ⟨n, power⟩ := Ideal.mem_radical_iff.mp (addParam.symm ▸ closed)
    obtain ⟨w, hw, v, hv, sum⟩ := Submodule.mem_sup.mp power
    exact ⟨w,hw,n,by simpa [← sum] using hv⟩
  let gen (y : R) := if hy : y ∈ s.erase x then (exchange y hy).choose else 0
  have spec (y : R) (hy : y ∈ s.erase x) :
      gen y ∈ P ∧ ∃ n : ℕ, y^n - gen y ∈ Ideal.span {x} := by
    simpa only [gen, dif_pos hy] using (exchange y hy).choose_spec
  let t := (s.erase x).image gen
  have uniquePair (Q : Ideal R) (prime : Q.IsPrime) (incl : (t : Set R) ⊆ Q) (xx : x ∈ Q) :
      Q = maximalIdeal R := by
    apply le_antisymm (le_maximalIdeal prime.ne_top)
    rw [← isolated, prime.radical_le_iff, Ideal.span_le]
    intro y hy
    by_cases eq : y = x
    · exact eq ▸ xx
    · have mem := Finset.mem_erase.mpr ⟨eq,hy⟩
      obtain ⟨n, diff⟩ := (spec y mem).2
      have wmem := incl (show gen y ∈ t from Finset.mem_image_of_mem gen mem)
      have add := Q.add_mem ((Ideal.span_singleton_le_iff_mem Q).mpr xx diff) wmem
      exact prime.mem_of_pow_mem n (by simpa using add)
  have minimal (q : Ideal R) (prime : q.IsPrime) (inside : (t : Set R) ⊆ q) (sub : q ≤ P) : P = q := by
    letI : q.IsPrime := prime
    letI : IsDomain (R ⧸ q) := Ideal.Quotient.isDomain q
    let g := Ideal.Quotient.mk q
    letI := IsLocalRing.of_surjective' g Ideal.Quotient.mk_surjective
    have contracted : (maximalIdeal (R ⧸ q)).comap g = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective g Ideal.Quotient.mk_surjective)
    have kerle (J : Ideal (R ⧸ q)) : q ≤ J.comap g := fun z hz => by
      change Ideal.Quotient.mk q z ∈ J
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
    have iso : (Ideal.span {g x}).radical = maximalIdeal (R ⧸ q) := by
      apply radical_eq_closed_point _ ((Ideal.span_singleton_le_iff_mem _).mpr
        (show x ∈ (maximalIdeal (R ⧸ q)).comap g from contracted.symm ▸ hx))
      intro J hJ inc
      apply Ideal.comap_injective_of_surjective g Ideal.Quotient.mk_surjective
      exact (uniquePair _ (hJ.comap g) (inside.trans (kerle J)) (inc (Ideal.mem_span_singleton_self _))).trans contracted.symm
    have small : Ring.KrullDimLE 1 (R ⧸ q) := ⟨by simpa using principal_cut_dimension (g x) iso⟩
    have Pprime : (P.map g).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by simpa [g] using sub)
    by_contra ne
    have nz : P.map g ≠ ⊥ := fun eq => ne (le_antisymm
      (by simpa [g] using ((Ideal.map_eq_bot_iff_le_ker g).mp eq)) sub)
    letI : (⊥ : Ideal (R ⧸ q)).IsPrime := Ideal.bot_prime
    have mx := (Ring.krullDimLE_one_iff_of_isPrime_bot.mp small) (P.map g) nz Pprime
    have full := congrArg (Ideal.comap g) (eq_maximalIdeal mx)
    rw [Ideal.comap_map_mk sub, contracted] at full
    exact proper.ne full
  let f := algebraMap R (Localization.AtPrime P)
  have contr : (maximalIdeal (Localization.AtPrime P)).comap f = P :=
    Localization.AtPrime.comap_maximalIdeal
  refine ⟨t.image f, ?_, radical_eq_closed_point _ (Ideal.span_le.mpr ?_) ?_⟩
  · have a := Finset.card_image_le (s := t) (f := f)
    have b := Finset.card_image_le (s := s.erase x) (f := gen)
    have c := Finset.card_erase_lt_of_mem member
    exact lt_of_le_of_lt (a.trans b) c
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    change gen y ∈ (maximalIdeal (Localization.AtPrime P)).comap f
    rw [contr]
    exact (spec y hy).1
  · intro J prime inc
    have sub : J.comap f ≤ P := (Ideal.comap_mono (f := f) (le_maximalIdeal prime.ne_top)).trans contr.le
    have eq := minimal _ (prime.comap f) (fun z hz =>
      inc (Ideal.subset_span (Finset.mem_image_of_mem f hz))) sub
    have same := congrArg (Ideal.map f) (eq.symm.trans contr.symm)
    simpa [f, IsLocalization.map_comap P.primeCompl (Localization.AtPrime P)] using same

/-- Local height bound for a section cut out by finitely many equations. Each
induction step localizes at a maximal proper predecessor of the closed point.
The same proof thus covers the two transverse cuts and the scale equation. -/
theorem finite_cut_dimension {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (s : Finset R) (isolated : (Ideal.span (s : Set R)).radical = maximalIdeal R) :
    ringKrullDim R ≤ s.card := by
  classical
  suffices bound : ∀ n : ℕ, ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      (t : Finset A), t.card = n → (Ideal.span (t : Set A)).radical = maximalIdeal A →
      ringKrullDim A ≤ (n : WithBot ℕ∞) by exact bound _ R s rfl isolated
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ t size iso
    rw [← IsLocalRing.maximalIdeal_primeHeight_eq_ringKrullDim]
    change (↑(Order.height (⊤ : PrimeSpectrum A)) : WithBot ℕ∞) ≤ n
    suffices ht : Order.height (⊤ : PrimeSpectrum A) ≤ (n : ℕ∞) by exact WithBot.coe_le_coe.mpr ht
    rw [Order.height_eq_iSup_lt_height]
    apply iSup₂_le
    intro q below
    let candidates : Set (Ideal A) := {P | P.IsPrime ∧ q.asIdeal ≤ P ∧ P < maximalIdeal A}
    obtain ⟨P, ⟨prime, sub, proper⟩, extreme⟩ :=
      wellFounded_gt.has_min candidates ⟨q.asIdeal,q.isPrime,le_rfl,below⟩
    have cover (J : Ideal A) (primeJ : J.IsPrime) (lt : P < J) : J = maximalIdeal A := by
      apply (le_maximalIdeal primeJ.ne_top).eq_of_not_lt
      exact fun less => extreme J ⟨primeJ, sub.trans lt.le, less⟩ lt
    have outside : ∃ x ∈ t, x ∉ P := by
      by_contra! contained
      exact (not_le_of_gt proper) (iso ▸ prime.radical_le_iff.mpr (Ideal.span_le.mpr contained))
    obtain ⟨x,mem,hx⟩ := outside
    obtain ⟨smaller, fewer, point⟩ := cuts_at_predecessor t x mem iso P proper cover hx
    haveI : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    have lt : smaller.card < n := size ▸ fewer
    have dim := ih smaller.card lt (Localization.AtPrime P) smaller rfl point
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), Ideal.height_eq_primeHeight] at dim
    have boundP : P.primeHeight ≤ (smaller.card : ℕ∞) := WithBot.coe_le_coe.mp dim
    have hq := (Order.height_mono (show q ≤ (⟨P,prime⟩ : PrimeSpectrum A) from sub)).trans boundP
    exact (add_le_add_right hq 1).trans (by exact_mod_cast Nat.succ_le_of_lt lt)

/-- The two-cut estimate in J.S5, including coincident or redundant cuts. -/
theorem two_cut_dimension (x y : R) (isolated : (Ideal.span {x,y}).radical = maximalIdeal R) :
    ringKrullDim R ≤ 2 := by
  classical
  have h := finite_cut_dimension ({x,y} : Finset R) (by simpa using isolated)
  have card : ({x,y} : Finset R).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  exact h.trans (by exact_mod_cast card)

/-- In the affine local ring, append the equation setting a nonzero bracket to
one. Isolation after all three equations gives the bound including scale. -/
theorem affine_three_cut_dimension (scale x y : R)
    (isolated : (Ideal.span {scale,x,y}).radical = maximalIdeal R) : ringKrullDim R ≤ 3 := by
  classical
  have h := finite_cut_dimension ({scale,x,y} : Finset R) (by simpa using isolated)
  have pair : ({x,y} : Finset R).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have card : ({scale,x,y} : Finset R).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right pair 1)
  exact h.trans (by exact_mod_cast card)

end Ericksen.AppendixJ
