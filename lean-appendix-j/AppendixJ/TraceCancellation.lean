import AppendixJ.TraceSymbol

set_option maxHeartbeats 1300000
namespace Ericksen.AppendixJ
open LinearMap Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem finiteImage_into_finite [FiniteDimensional ℂ W] (f : V →ₗ[ℂ] W) :
    FiniteImage f := (Submodule.fg_iff_finiteDimensional _).mpr inferInstance

/-- Restrict to an invariant finite-dimensional subspace containing the
range of the commutator. The restricted trace is zero by cyclicity. -/
theorem traceBracket_vanish (L : Submodule ℂ V) (fg : L.FG) (f g : Module.End ℂ V)
    (hf : ∀ x ∈ L, f x ∈ L) (hg : ∀ x ∈ L, g x ∈ L)
    (h : ∀ x, f (g x) - g (f x) ∈ L) : traceBracket f g = 0 := by
  haveI := (Submodule.fg_iff_finiteDimensional _).mp fg
  let d := (f*g-g*f).codRestrict L h
  let F := f.restrict (p := L) (q := L) (fun {x} => hf x)
  let G := g.restrict (p := L) (q := L) (fun {x} => hg x)
  have e : d.comp L.subtype = F*G-G*F := rfl
  change finiteTrace V (L.subtype.comp d) = 0
  rw [finiteTrace_cycle d _ (finiteImage_into_finite d),e,map_sub]
  exact sub_eq_zero.mpr (finiteTrace_cycle G F (finiteImage_into_finite G))

theorem traceBracket_lift (j : V →ₗ[ℂ] W) (L : Submodule ℂ W) (fg : (L.comap j).FG)
    (f g : Module.End ℂ V) (a b : Module.End ℂ W)
    (ha : ∀ y ∈ L, a y ∈ L) (hb : ∀ y ∈ L, b y ∈ L)
    (comm : ∀ y, a (b y) = b (a y))
    (ef : ∀ x, a (j x) - j (f x) ∈ L) (eg : ∀ x, b (j x) - j (g x) ∈ L) :
    traceBracket f g = 0 := by
  refine traceBracket_vanish (L.comap j) fg f g (fun x hx => ?_) (fun x hx => ?_) (fun x => ?_)
  · exact show j (f x) ∈ L from (sub_sub_cancel _ _ : a (j x) - (a (j x) - j (f x)) = _) ▸
      L.sub_mem (ha _ hx) (ef x)
  · exact show j (g x) ∈ L from (sub_sub_cancel _ _ : b (j x) - (b (j x) - j (g x)) = _) ▸
      L.sub_mem (hb _ hx) (eg x)
  · change j _ ∈ L
    have m := L.sub_mem (L.add_mem (hb _ (ef x)) (eg (f x)))
      (L.add_mem (ha _ (eg x)) (ef (g x)))
    rw [map_sub,map_sub,comm] at m
    rw [map_sub]
    convert m using 1
    abel

/-- Simultaneous linear lifting modulo the subspace of rational functions
with the allowed poles. The lift need not be a retraction. -/
theorem lift_modulo (j : V →ₗ[ℂ] W) (L : Submodule ℂ W)
    (cover : ∀ y, ∃ x, y - j x ∈ L) :
    ∃ p : W →ₗ[ℂ] V, ∀ y, y - j (p y) ∈ L := by
  let s := j.coprod L.subtype
  have sur : Function.Surjective s := by
    intro y
    obtain ⟨x,h⟩ := cover y
    exact ⟨(x,⟨_,h⟩),show j x + (y - j x) = y by abel⟩
  obtain ⟨p,h⟩ := s.exists_rightInverse_of_surjective (range_eq_top.mpr sur)
  refine ⟨(LinearMap.fst ℂ V L).comp p,fun y => ?_⟩
  have e : j (p y).1 + ((p y).2 : W) = y := DFunLike.congr_fun h y
  exact (eq_sub_of_add_eq' e).symm ▸ (p y).2.property

/-- The two rational multiplications commute. Correcting the local
operators by finite-rank maps allows their commutator to be traced
entirely on the finite space of bounded rational sections. -/
theorem traceBracket_cancel (j : V →ₗ[ℂ] W) (L : Submodule ℂ W) (fg : (L.comap j).FG)
    (cover : ∀ y, ∃ x, y - j x ∈ L)
    (f g : Module.End ℂ V) (a b : Module.End ℂ W)
    (ha : ∀ y ∈ L, a y ∈ L) (hb : ∀ y ∈ L, b y ∈ L)
    (comm : ∀ y, a (b y) = b (a y))
    (ef : FiniteImage (a.comp j - j.comp f)) (eg : FiniteImage (b.comp j - j.comp g)) :
    traceBracket f g = 0 := by
  obtain ⟨p,h⟩ := lift_modulo j L cover
  let F := f + p.comp (a.comp j - j.comp f)
  let G := g + p.comp (b.comp j - j.comp g)
  have df : FiniteImage (F-f) := by unfold F; rw [add_sub_cancel_left]; exact ef.post p
  have dg : FiniteImage (G-g) := by unfold G; rw [add_sub_cancel_left]; exact eg.post p
  rw [← traceBracket_change df,← traceBracket_change_right dg]
  refine traceBracket_lift j L fg F G a b ha hb comm (fun x => ?_) (fun x => ?_)
  · unfold F
    rw [add_apply,map_add,← sub_sub]
    exact h _
  · unfold G
    rw [add_apply,map_add,← sub_sub]
    exact h _

end Ericksen.AppendixJ
