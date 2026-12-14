import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic

set_option maxHeartbeats 1000000
namespace Ericksen.AppendixJ
open Module LinearMap
variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

/-- A linear extension of finite summation. Only its values on finite
diagonals are used to compute traces. -/
theorem finite_sum_extension (I : Type) :
    ∃ S : (I → ℂ) →ₗ[ℂ] ℂ, ∀ x : I →₀ ℂ, S x = x.sum (fun _ z => z) := by
  let j : (I →₀ ℂ) →ₗ[ℂ] (I → ℂ) := Finsupp.lcoeFun
  obtain ⟨p,h⟩ := j.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (fun x y e => Finsupp.ext fun i => congrFun e i))
  let s : (I →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lsum ℂ (fun _ => LinearMap.id)
  refine ⟨s.comp p,fun x => ?_⟩
  change s ((p.comp j) x) = _
  rw [h]
  rfl

/-- This extension to arbitrary endomorphisms is a bookkeeping device.
Cyclicity below is used only when at least one factor has finite rank. -/
noncomputable def finiteTrace (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ V →ₗ[ℂ] ℂ :=
  let b := Basis.ofVectorSpace ℂ V
  (finite_sum_extension _).choose.comp
    (show Module.End ℂ V →ₗ[ℂ] (Basis.ofVectorSpaceIndex ℂ V → ℂ) from
    { toFun := fun f i => b.coord i (f (b i))
      map_add' := by intro f g; ext; simp
      map_smul' := by intro c f; ext; simp })

theorem finiteTrace_rank_one (f : V →ₗ[ℂ] ℂ) (v : V) :
    finiteTrace V (f.smulRight v) = f v := by
  classical
  let b := Basis.ofVectorSpace ℂ V
  let s := (b.repr v).support
  let w := Finsupp.onFinset s (fun i => b.repr v i * f (b i))
    (fun i h => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h))
  have eq : (fun i => b.coord i ((f.smulRight v) (b i))) = ⇑w := by
    funext i
    change _ = b.repr v i * f (b i)
    rw [smulRight_apply,map_smul,smul_eq_mul,mul_comm,Basis.coord_apply]
  change (finite_sum_extension _).choose (fun i => b.coord i ((f.smulRight v) (b i))) = _
  rw [eq,(finite_sum_extension _).choose_spec]
  have sub : w.support ⊆ s := by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul (Finsupp.mem_support_iff.mp hi))
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp)]
  have h := congrArg f (b.linearCombination_repr v)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at h
  simpa only [map_smul,smul_eq_mul] using h

def FiniteImage (f : V →ₗ[ℂ] W) := (LinearMap.range f).FG

theorem finiteImage_of_bound {f : V →ₗ[ℂ] W} {L : Submodule ℂ W}
    (fg : L.FG) (inc : ∀ x, f x ∈ L) : FiniteImage f := by
  haveI := (Submodule.fg_iff_finiteDimensional _).mp fg
  exact (Submodule.fg_iff_finiteDimensional _).mpr (FiniteDimensional.of_injective
    (Submodule.inclusion (show LinearMap.range f ≤ L by rintro _ ⟨x,rfl⟩; exact inc x))
    (Submodule.inclusion_injective _))

theorem FiniteImage.pre {g : W →ₗ[ℂ] X} (h : FiniteImage g) (f : V →ₗ[ℂ] W) :
    FiniteImage (g.comp f) := finiteImage_of_bound h (fun x => ⟨f x,rfl⟩)

theorem FiniteImage.post {f : V →ₗ[ℂ] W} (h : FiniteImage f) (g : W →ₗ[ℂ] X) :
    FiniteImage (g.comp f) :=
  finiteImage_of_bound (h.map g) (fun x => ⟨f x,⟨x,rfl⟩,rfl⟩)

theorem FiniteImage.sub {f g : V →ₗ[ℂ] W} (h : FiniteImage f) (k : FiniteImage g) :
    FiniteImage (f-g) :=
  finiteImage_of_bound (h.sup k) (fun x => Submodule.sub_mem _
    (Submodule.mem_sup_left ⟨x,rfl⟩) (Submodule.mem_sup_right ⟨x,rfl⟩))

theorem finiteTrace_cycle (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) (h : FiniteImage f) :
    finiteTrace V (g.comp f) = finiteTrace W (f.comp g) := by
  haveI := (Submodule.fg_iff_finiteDimensional _).mp h
  let b := Module.finBasis ℂ (LinearMap.range f)
  let a := fun i => (b.coord i).comp f.rangeRestrict
  have e : f = ∑ i, (a i).smulRight (b i : W) := by
    ext v
    simp only [LinearMap.sum_apply,smulRight_apply]
    have t := congrArg (LinearMap.range f).subtype (b.sum_repr (f.rangeRestrict v))
    simp only [map_sum,map_smul] at t
    exact t.symm
  have left : g.comp f = ∑ i, g.comp ((a i).smulRight (b i : W)) := by
    refine (congrArg (fun z : V →ₗ[ℂ] W => g.comp z) e).trans ?_
    ext; simp
  have right : f.comp g = ∑ i, ((a i).smulRight (b i : W)).comp g := by
    refine (congrArg (fun z : V →ₗ[ℂ] W => z.comp g) e).trans ?_
    ext; simp
  rw [left,right,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l : g.comp ((a i).smulRight (b i : W)) = (a i).smulRight (g (b i)) := by
    ext; simp
  rw [l,finiteTrace_rank_one]
  change _ = finiteTrace W (((a i).comp g).smulRight (b i : W))
  rw [finiteTrace_rank_one]
  rfl

end Ericksen.AppendixJ
