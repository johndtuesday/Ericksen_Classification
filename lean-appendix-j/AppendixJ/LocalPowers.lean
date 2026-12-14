import AppendixJ.CurveParameter

set_option maxHeartbeats 1700000
namespace Ericksen.AppendixJ
open MvPolynomial
variable {K : Type} [Field K] {O : Subring K}

/-- A uniformizer in a Noetherian ring of local fractions. -/
structure LocalParameter (O : Subring K) (t : O) : Prop where
  noeth : IsNoetherianRing O
  nz : t ≠ 0
  nonunit : ¬ IsUnit t
  divides : ∀ a : O, ¬ IsUnit a → t ∣ a
  fractions : ∀ a : K, ∃ b c : O, c ≠ 0 ∧ a * (c : K) = (b : K)

variable {t : O} (H : LocalParameter O t)

include H in
theorem LocalParameter.factor (a : O) (nz : a ≠ 0) :
    ∃ (n : ℕ) (u : O), IsUnit u ∧ a = t^n * u := by
  haveI := H.noeth
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nz rfl).elim
  | unit a u => exact ⟨0,a,u,by simp⟩
  | mul a i ha hi ih =>
    obtain ⟨n,u,hu,e⟩ := ih ha
    obtain ⟨v,hv⟩ := H.divides i hi.not_isUnit
    have unit := (hi.isUnit_or_isUnit hv).resolve_left H.nonunit
    exact ⟨n+1,v*u,unit.mul hu,by rw [e,hv,pow_succ]; ring⟩

include H in
/-- Cancel the smaller power. Every nonzero field element or its
inverse is in the local ring. This decision is independent of residues
of differentials. -/
theorem LocalParameter.dichotomy (a : K) (nz : a ≠ 0) : a ∈ O ∨ a⁻¹ ∈ O := by
  obtain ⟨b,c,nc,h⟩ := H.fractions a
  have cn : (c : K) ≠ 0 := fun e => nc (Subtype.ext e)
  have bn : (b : K) ≠ 0 := h ▸ mul_ne_zero nz cn
  obtain ⟨m,u,hu,e⟩ := H.factor b (fun e => bn (congrArg Subtype.val e))
  obtain ⟨n,v,hv,f⟩ := H.factor c nc
  have comp (l k : ℕ) (w z : O) (uz : IsUnit z) (le : k ≤ l) : t^k*z ∣ t^l*w := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨y,hy⟩ := uz.exists_right_inv
    refine ⟨y*(t^r*w),?_⟩
    rw [pow_add,mul_assoc,mul_assoc,← mul_assoc z,hy,one_mul]
  rcases le_total n m with le|le
  · obtain ⟨w,hw⟩ : c ∣ b := by rw [e,f]; exact comp _ _ _ _ hv le
    have aw : a = (w : K) := mul_right_cancel₀ cn (h.trans
      ((congrArg Subtype.val hw).trans (mul_comm (c : K) w)))
    exact Or.inl (aw.symm ▸ w.property)
  · obtain ⟨w,hw⟩ : b ∣ c := by rw [e,f]; exact comp _ _ _ _ hu le
    have aw : a⁻¹ = (w : K) := by
      apply mul_right_cancel₀ bn
      conv_lhs => rw [← h,inv_mul_cancel_left₀ nz]
      exact (congrArg Subtype.val hw).trans (mul_comm (b : K) w)
    exact Or.inr (aw.symm ▸ w.property)

local notation "P" => MvPolynomial (Fin 17) ℂ
variable [Algebra ℂ K] {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
  (G : GenericSlice K Z) {x : Fin 17 → ℂ} {q : Fin 17} (y : OnSlice Z (eval x) q)

theorem GenericSlice.local_parameter (A : ConeDifferential Z B)
    (T : TangentFrame A (G.localMap q) q) (V : TangentFrame A (eval x) q) (same : T.s = V.s)
    (gen : PolynomialFractions G.φ) (one : A.dim = 1) (i : Fin A.dim) :
    LocalParameter (G.ring q x) (G.uniformizer y (T.s i)) := by
  have nz := G.uniformizer_nonzero y A T gen i
  refine ⟨G.local_noetherian y,nz,?_,?_,?_⟩
  · intro u
    exact (u.map (G.regular y).ρ).ne_zero (G.uniformizer_zero y _)
  · intro a h
    rw [same] at nz ⊢
    exact G.parameter_divides y A V one i nz a
      (Classical.byContradiction fun ne => h ((G.regular y).units a ne))
  · intro a
    obtain ⟨n,d,nd,e⟩ := G.chart_fractions y gen a
    exact ⟨(G.regular y).ψ n,(G.regular y).ψ d,fun z => nd (congrArg Subtype.val z),e⟩

end Ericksen.AppendixJ
