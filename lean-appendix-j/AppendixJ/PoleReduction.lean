import AppendixJ.ResidueCoordinate

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)

/-- A residue c means that after subtracting c dt/t the form is the
sum of a regular and an exact differential. Coefficients here use dt. -/
def ResidueCoordinate.Expansion (a : K) (c : ℂ) : Prop :=
  ∃ b r : K, r ∈ O ∧ a = U.D b + algebraMap ℂ K c / (U.t : K) + r

variable {U} {a b : K} {c d : ℂ}

theorem ResidueCoordinate.Expansion.add (h : U.Expansion a c) (k : U.Expansion b d) :
    U.Expansion (a+b) (c+d) := by
  obtain ⟨f,r,hr,e⟩ := h
  obtain ⟨g,s,hs,l⟩ := k
  exact ⟨f+g,r+s,O.add_mem hr hs,by rw [e,l,map_add,map_add,add_div]; ring⟩

theorem ResidueCoordinate.Expansion.smul (h : U.Expansion a c) (z : ℂ) :
    U.Expansion (z • a) (z * c) := by
  obtain ⟨f,r,hr,e⟩ := h
  refine ⟨z • f,algebraMap ℂ K z * r,O.mul_mem (U.scalar z) hr,?_⟩
  have sm : U.D (z • f) = z • U.D f := U.D.toLinearMap.map_smul _ _
  rw [e,sm,map_mul,Algebra.smul_def,Algebra.smul_def]
  ring

theorem ResidueCoordinate.Expansion.unique (h : U.Expansion a c) (k : U.Expansion a d) :
    c = d := by
  obtain ⟨f,r,hr,e⟩ := h
  obtain ⟨g,s,hs,l⟩ := k
  have m : algebraMap ℂ K (c-d) / (U.t : K) = U.D (g-f) + (s-r) := by
    rw [map_sub,sub_div,map_sub]
    linear_combination l - e
  have reg : (U.t : K) * U.D (g-f) ∈ O := by
    have eq : (U.t : K) * U.D (g-f) = algebraMap ℂ K (c-d) - U.t * (s-r) := by
      rw [eq_sub_iff_add_eq.mpr m.symm,mul_sub,mul_div_cancel₀ _ U.nz]
    rw [eq]
    exact O.sub_mem (U.scalar _) (O.mul_mem U.t.property (O.sub_mem hs hr))
  apply sub_eq_zero.mp
  apply U.no_simple_unit
  rw [m]
  exact O.add_mem (U.preserves _ (U.primitive_regular _ reg)) (O.sub_mem hs hr)

variable (U)

theorem ResidueCoordinate.exact_term (f : K) : U.Expansion (U.D f) 0 :=
  ⟨f,0,O.zero_mem,by simp⟩

theorem ResidueCoordinate.regular_term (h : a ∈ O) : U.Expansion a 0 :=
  ⟨0,a,h,by simp⟩

theorem ResidueCoordinate.simple_term (c : ℂ) :
    U.Expansion (algebraMap ℂ K c / (U.t : K)) c := ⟨0,0,O.zero_mem,by simp⟩

/-- All negative powers other than the simple pole have rational primitives. -/
theorem ResidueCoordinate.higher_term (c : ℂ) (n : ℕ) (pos : n ≠ 0) :
    U.Expansion (algebraMap ℂ K c / (U.t : K)^(n+1)) 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hn : (n : K) ≠ 0 := by exact_mod_cast pos
  have nt := U.nz
  let v := -(c / n) • ((U.t : K)^n)⁻¹
  have h : U.D v = algebraMap ℂ K c / (U.t : K)^(n+1) := by
    unfold v
    have sm (z : ℂ) (x : K) : U.D (z • x) = z • U.D x := U.D.toLinearMap.map_smul _ _
    rw [sm,Algebra.smul_def,map_neg,map_div₀,map_natCast,
      U.D.leibniz_inv,smul_eq_mul,log_power_rule U.D _ nt,U.normalized,pow_succ]
    have np := pow_ne_zero n nt
    generalize eq : (U.t : K)^n = w at np ⊢
    field_simp
    rw [pow_succ,eq]
    ring
  rw [← h]
  exact U.exact_term v

theorem ResidueCoordinate.reduce (n : ℕ) (w : O) :
    ∃ c, U.Expansion ((w : K) / (U.t : K)^n) c := by
  induction n generalizing w with
  | zero =>
    rw [pow_zero,div_one]
    exact ⟨0,U.regular_term w.property⟩
  | succ n ih =>
    obtain ⟨z,e⟩ := U.split w
    have eq : (w : K) / (U.t : K)^(n+1) =
        algebraMap ℂ K (U.val w) / (U.t : K)^(n+1) + (z : K) / (U.t : K)^n := by
      rw [e,add_div,pow_succ',mul_div_mul_left _ _ U.nz]
    rw [eq]
    obtain ⟨c,h⟩ := ih z
    by_cases hn : n = 0
    · subst n
      rw [zero_add,pow_one]
      exact ⟨_,(U.simple_term _).add h⟩
    · exact ⟨_,(U.higher_term _ _ hn).add h⟩

theorem ResidueCoordinate.expansion_exists (a : K) : ∃ c, U.Expansion a c := by
  obtain ⟨n,h⟩ := U.clear a
  obtain ⟨c,e⟩ := U.reduce n ⟨_,h⟩
  exact ⟨c,(mul_div_cancel_left₀ a (pow_ne_zero n U.nz)) ▸ e⟩

end Ericksen.AppendixJ
