import AppendixJ.ConstantCoframe
import AppendixJ.ConstantNormalization
import AppendixJ.HeisenbergMinors

namespace Ericksen.AppendixJ

/-- All 21 constant coframe equations, with the selected first and
second derivatives zero. The middle squared stretch has been set to one. -/
structure ConstantJet (s u : ℂ) (v : Fin 17 → ℂ) : Prop where
  tail : ConstantTail v
  characters : ConstantCharacters v
  first : ConstantCurvatureZero v ![1,1,1]
  second : ConstantCurvatureZero v ![s,1,u]

theorem center_matrix_closed (k v w : ℂ) : ConstantClosure (centerMatrix k v w) := by
  constructor <;> simp only [centerMatrix] <;> ring

theorem center_matrix_flat (k v w A B C : ℂ) (null : A+B*v^2+C*w^2 = 0) :
    FixedFlat (centerMatrix k v w) A B C := by
  constructor <;> simp only [fixedSection,fixedMixed,turnBracket,centerMatrix]
  · linear_combination k^2*(-3*A+B*v^2+C*w^2)*null
  · linear_combination k^2*(A-3*B*v^2+C*w^2)*null
  · linear_combination k^2*(A+B*v^2-3*C*w^2)*null
  · linear_combination k^2*v*w*null
  · linear_combination k^2*w*null
  · linear_combination k^2*v*null

/-- Converse in the actual order of the 21 scalar tests, including a
zero scale. No minor, arithmetic witness, or nonattachment input is used. -/
theorem scaled_center_jet {s u v w : ℂ} (hs : s ≠ 0) (hu : u ≠ 0)
    (null : jointNullCenter s u ![1,v,w]) (k : ℂ) :
    ConstantJet s u (k • heisenbergState v w) := by
  have ch := (constant_characters_iff (k • heisenbergState v w)).mpr
    (by rw [read_scaled_center]; exact center_matrix_closed _ _ _)
  refine ⟨scaled_center_tail _ _ _,ch,?_,?_⟩
  · apply (constant_flat_iff _ one_ne_zero one_ne_zero one_ne_zero (ch.1 1)).mpr
    rw [read_scaled_center]
    exact center_matrix_flat _ _ _ _ _ _ (by simpa using null.1)
  · apply (constant_flat_iff _ hs one_ne_zero hu (ch.1 1)).mpr
    rw [read_scaled_center]
    exact center_matrix_flat _ _ _ _ _ _ (by simpa using null.2)

/-- Exhaustion of the nonvertex constant jets, at an arbitrary simple
nonzero diagonal spectrum. The scalar is recovered from the state itself. -/
theorem constant_jet_normal_form {s u : ℂ} (spec : SimpleRuler s 1 u)
    {x : Fin 17 → ℂ} (jet : ConstantJet s u x) (nz : x ≠ 0) :
    x 6 ≠ 0 ∧ ∃ v w : ℂ, jointNullCenter s u ![1,v,w] ∧ x = x 6 • heisenbergState v w := by
  have h := closure_cyclic ((constant_characters_iff x).mp jet.characters)
  have g := (constant_flat_iff _ one_ne_zero one_ne_zero one_ne_zero (jet.characters.1 1)).mp jet.first
  have d := (constant_flat_iff _ spec.a one_ne_zero spec.c (jet.characters.1 1)).mp jet.second
  have balanced := constant_balanced spec h g d
  obtain ⟨tr,other⟩ := balanced_null_traces spec balanced g d
  rw [one_mul] at other
  have pivot := constant_pivot spec.bc.symm jet.tail nz balanced tr other g
  obtain ⟨v,w,null,eq⟩ := normalized_constant_matrix balanced g tr other pivot
  refine ⟨pivot,v,w,null,constant_ext jet.tail (scaled_center_tail _ _ _) ?_⟩
  rw [read_scaled_center]
  exact eq

/-- A statement on weighted orbits. On constant jets the higher weights
act on zero entries, so the only remaining scale is the bracket scale. -/
theorem constant_jet_iff_ray {s u : ℂ} (spec : SimpleRuler s 1 u) (x : Fin 17 → ℂ) :
    ConstantJet s u x ∧ x ≠ 0 ↔
      ∃ (v w : ℂ) (k : ℂˣ), jointNullCenter s u ![1,v,w] ∧
        x = scale cylinderWeight k (heisenbergState v w) := by
  have tail (v w : ℂ) : ConstantTail (heisenbergState v w) := by
    simpa using scaled_center_tail 1 v w
  constructor
  · rintro ⟨jet,nz⟩
    obtain ⟨pivot,v,w,null,eq⟩ := constant_jet_normal_form spec jet nz
    exact ⟨v,w,Units.mk0 _ pivot,null,by rw [constant_scale_eq _ _ (tail v w)]; exact eq⟩
  · rintro ⟨v,w,k,null,rfl⟩
    rw [constant_scale_eq _ _ (tail v w)]
    refine ⟨scaled_center_jet spec.a spec.c null _,fun zero => k.ne_zero ?_⟩
    simpa [heisenbergState] using congrFun zero (6 : Fin 17)

/-- The slice is in bijection with the simultaneous null centers.
Surjectivity is the exhaustion step. The inverse reads slots 7 and 8. -/
noncomputable def constantSliceEquiv {s u : ℂ} (spec : SimpleRuler s 1 u) :
    {c : ℂ × ℂ // jointNullCenter s u ![1,c.1,c.2]} ≃
      {x : Fin 17 → ℂ // ConstantJet s u x ∧ x 6 = 1} := by
  let f : {c : ℂ × ℂ // jointNullCenter s u ![1,c.1,c.2]} →
      {x : Fin 17 → ℂ // ConstantJet s u x ∧ x 6 = 1} :=
    fun c => ⟨heisenbergState c.val.1 c.val.2,
      by simpa using scaled_center_jet spec.a spec.c c.property 1,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d eq
    have same := congrArg Subtype.val eq
    exact Subtype.ext (Prod.ext (congrFun same 7) (congrFun same 8))
  · rintro ⟨x,jet,pivot⟩
    have nz : x ≠ 0 := fun zero => one_ne_zero (pivot.symm.trans (congrFun zero 6))
    obtain ⟨_,v,w,null,eq⟩ := constant_jet_normal_form spec jet nz
    rw [pivot,one_smul] at eq
    exact ⟨⟨(v,w),null⟩,Subtype.ext eq.symm⟩

theorem ordered_simple_ruler {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (u1 : 1 < u) :
    SimpleRuler (s : ℂ) 1 (u : ℂ) := by
  constructor
  · exact_mod_cast s0.ne'
  · exact one_ne_zero
  · exact_mod_cast (show u ≠ 0 by linarith)
  · exact_mod_cast s1.ne
  · exact_mod_cast u1.ne
  · exact_mod_cast (s1.trans u1).ne'

/-- Count the normalized constant solutions of the full 21-row system,
including the derivative slots and the recovered bracket scale. -/
theorem four_constant_jets {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (u1 : 1 < u) :
    Nat.card {x : Fin 17 → ℂ // ConstantJet s u x ∧ x 6 = 1} = 4 := by
  rw [← Nat.card_congr (constantSliceEquiv (ordered_simple_ruler s0 s1 u1))]
  exact four_center_count s0 s1 u1

end Ericksen.AppendixJ
