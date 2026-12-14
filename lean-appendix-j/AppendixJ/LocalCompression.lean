import AppendixJ.TraceSymbol
import AppendixJ.ChartResidue

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace Ericksen.AppendixJ
open LinearMap Module
variable {K : Type} [Field K] [Algebra ℂ K] {O : Subring K} (U : ResidueCoordinate O)

/-- The regular subspace supplied by the chart. -/
def ResidueCoordinate.space : Submodule ℂ K where
  carrier := O
  zero_mem' := O.zero_mem
  add_mem' := O.add_mem
  smul_mem' c a h := by rw [Algebra.smul_def]; exact O.mul_mem (U.scalar c) h

local notation "B" => (U.space : Type)

noncomputable def ResidueCoordinate.project : K →ₗ[ℂ] B :=
  (U.space.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.space.subtype_injective)).choose

theorem ResidueCoordinate.project_fix (x : B) : U.project x = x :=
  DFunLike.congr_fun ((U.space.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.space.subtype_injective)).choose_spec) x

theorem ResidueCoordinate.project_reg (x : K) (hx : x ∈ O) :
    (U.project x : K) = x := congrArg Subtype.val (U.project_fix ⟨x,hx⟩)

noncomputable def ResidueCoordinate.action : K →ₗ[ℂ] Module.End ℂ B where
  toFun a := U.project.comp (((LinearMap.mul ℂ K) a).comp U.space.subtype)
  map_add' := by intro a b; ext x; simp [add_mul]
  map_smul' := by intro c a; ext x; simp [smul_mul_assoc]

theorem ResidueCoordinate.action_apply (a : K) (x : B) :
    U.action a x = U.project (a * (x : K)) := rfl

theorem ResidueCoordinate.action_reg (a : K) (ha : a ∈ O) (x : B) :
    (U.action a x : K) = a * (x : K) :=
  U.project_reg _ (O.mul_mem ha x.property)

noncomputable def ResidueCoordinate.value : B →ₗ[ℂ] ℂ where
  toFun x := U.val ⟨(x : K),x.property⟩
  map_add' x y := U.val.map_add ⟨_,x.property⟩ ⟨_,y.property⟩
  map_smul' c x := by
    change U.val ⟨c • (x : K),_⟩ = c * U.val ⟨_,x.property⟩
    have e : (⟨c • (x : K),U.space.smul_mem c x.property⟩ : O) =
        ⟨_,U.scalar c⟩ * (⟨_,x.property⟩ : O) := Subtype.ext (Algebra.smul_def c (x : K))
    rw [e,map_mul,U.fixes]

include U in
/-- Multiplication by any fixed rational function gives only finitely
many independent principal parts on regular functions. -/
theorem ResidueCoordinate.polar_bound {W : Type} [AddCommGroup W] [Module ℂ W]
    (p : K →ₗ[ℂ] W) (van : ∀ b ∈ O, p b = 0) (a : K) :
    ∃ L : Submodule ℂ W, L.FG ∧ ∀ b ∈ O, p (a*b) ∈ L := by
  obtain ⟨n,h⟩ := U.clear a
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact ⟨⊥,Submodule.fg_bot,fun b hb => van _ (O.mul_mem h hb)⟩
  | succ n ih =>
    rw [pow_succ,mul_assoc,mul_comm (U.t : K)] at h
    obtain ⟨L,fg,hL⟩ := ih _ h
    refine ⟨L ⊔ Submodule.span ℂ {p a},fg.sup (Submodule.fg_span_singleton _),fun b hb => ?_⟩
    obtain ⟨w,e⟩ := U.split ⟨b,hb⟩
    let c := U.val ⟨b,hb⟩
    have eq : a*b = (a*U.t)*w + c • a := by
      change b = algebraMap ℂ K c + U.t * (w : K) at e
      rw [e,Algebra.smul_def]; ring
    rw [eq,map_add,map_smul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hL _ w.property))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

noncomputable def ResidueCoordinate.polar (a : K) : B →ₗ[ℂ] K :=
  ((LinearMap.mul ℂ K) a).comp U.space.subtype - U.space.subtype.comp (U.action a)

theorem ResidueCoordinate.polar_finite (a : K) : FiniteImage (U.polar a) := by
  obtain ⟨L,fg,h⟩ := U.polar_bound (LinearMap.id - U.space.subtype.comp U.project)
    (fun b hb => sub_eq_zero.mpr (U.project_reg b hb).symm) a
  exact finiteImage_of_bound fg (fun x => h _ x.property)

noncomputable def ResidueCoordinate.compression : Compression K B where
  T := U.action
  one := by ext x; simp [U.action_apply,U.project_fix]
  defect f g := by
    have e : U.action (f*g) - U.action f * U.action g =
        (U.project.comp ((LinearMap.mul ℂ K) f)).comp (U.polar g) := by
      ext x
      simp [action_apply,polar,mul_sub,mul_assoc]
    rw [e]
    exact (U.polar_finite g).post _

theorem ResidueCoordinate.symbol_regular (a f : K) (ha : a ∈ O) (hf : f ∈ O) :
    U.compression.symbol a f = 0 := by
  have e : U.action a * U.action f = U.action f * U.action a := by
    ext x
    simp only [Module.End.mul_apply,U.action_reg _ ha,U.action_reg _ hf]
    ring
  change finiteTrace B (U.action a * U.action f - U.action f * U.action a) = 0
  rw [e,sub_self,map_zero]

end Ericksen.AppendixJ
