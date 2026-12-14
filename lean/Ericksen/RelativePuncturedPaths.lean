import Ericksen.PuncturedPathApproximation

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local
open scoped unitInterval

/-- A Cartesian square with fixed path endpoints and image avoiding the
center defines a homotopy relative to the endpoints in punctured space. -/
theorem homotopic_of_cartesian_square {p : V} {x y : {z : V // z≠p}}
    (a b : Path x y) (H : I×I→V) (ct : Continuous H) (avoid : ∀ z,H z≠p)
    (start : ∀ s,H (0,s)=(a s).val) (finish : ∀ s,H (1,s)=(b s).val)
    (left : ∀ t,H (t,0)=x.val) (right : ∀ t,H (t,1)=y.val) : a.Homotopic b := by
  refine ⟨{ toFun := fun z=>⟨H z,avoid z⟩
            continuous_toFun := ct.subtype_mk _
            map_zero_left := fun s=>Subtype.ext (start s)
            map_one_left := fun s=>Subtype.ext (finish s)
            prop' := ?_ }⟩
  intro t s hs
  rcases hs with h|h
  · subst s;exact Subtype.ext ((left t).trans (congrArg Subtype.val a.source).symm)
  · change s=1 at h;subst s;exact Subtype.ext ((right t).trans (congrArg Subtype.val a.target).symm)

/-- Every path in punctured Cartesian space is homotopic relative to its
endpoints to the restriction of a globally C¹ Cartesian curve. The
approximating curve avoids the center on the closed unit interval. -/
theorem smooth_punctured_path_representative {p : V} {x y : {z : V // z≠p}} (a : Path x y) :
    ∃ (g : ℝ→V) (b : Path x y),ContDiff ℝ 1 g ∧ (∀ s : I,(b s).val=g s) ∧ a.Homotopic b := by
  let f:=fun s : I=>(a s).val
  have ct : Continuous f:=continuous_subtype_val.comp a.continuous
  obtain ⟨ε,pos,far⟩:=path_clearance p f ct (fun s=>(a s).2)
  obtain ⟨g,dg,h0,h1,close⟩:=endpoint_cartesian_approximation f ct pos
  let H:=fun z : I×I=>f z.2+(z.1:ℝ) • (g z.2-f z.2)
  have avoid (z : I×I) : H z≠p:=by
    intro eq
    have len : ‖(z.1:ℝ) • (g z.2-f z.2)‖<ε:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2).trans_lt (close z.2)
    have d : (z.1:ℝ) • (g z.2-f z.2)=p-f z.2:=by rw [←eq];simp [H]
    rw [d,norm_sub_rev] at len;exact (not_lt_of_ge (far z.2)) len
  have last (s : I) : H (1,s)=g s:=by simp [H]
  let b : Path x y := {
    toFun := fun s=>⟨g s,last s ▸ avoid (1,s)⟩
    continuous_toFun := (dg.continuous.comp continuous_subtype_val).subtype_mk _
    source' := Subtype.ext (h0.trans (congrArg Subtype.val a.source))
    target' := Subtype.ext (h1.trans (congrArg Subtype.val a.target)) }
  refine ⟨g,b,dg,fun _=>rfl,homotopic_of_cartesian_square a b H ?_ avoid (fun s=>by simp [H,f]) last ?_ ?_⟩
  · exact (ct.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      (((dg.continuous.comp continuous_subtype_val).comp continuous_snd).sub (ct.comp continuous_snd)))
  · intro t;simp [H,h0,f]
  · intro t;simp [H,h1,f]

end
end Ericksen.Plane.Dilation
