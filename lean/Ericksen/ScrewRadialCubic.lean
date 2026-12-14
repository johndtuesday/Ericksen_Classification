import Ericksen.ScrewBandAxialZero

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The three-weight splitting is equivalent to the square-free annihilating
polynomial (X+2)(X+1)(X-1). It imposes no dimension on any weight space. -/
theorem radial_split_iff_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) :
    radialSplit A ↔ ∀ u,A (A (A u))=(-2:ℝ) • A (A u)+A u+(2:ℝ) • u := by
  constructor
  · intro split u
    obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split u
    simp only [map_add,hx,hy,hz,map_smul]
    module
  · intro cubic u
    refine ⟨fastPart A u,slowPart A u,growingPart A u,?_,?_,?_,?_⟩ <;>
      simp only [fastPart,slowPart,growingPart,radialFilter,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
        map_sub,map_smul,cubic] <;> module

/-- The only cubic identities that need checking on the actual ideal tangent
are its twenty old coordinates. The two normalized pitch coordinates satisfy
the cubic automatically at every radial fixed point. -/
theorem pitched_split_iff_core_cubic {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {o} (rf : screwStateField d G 0 o=0) :
    let A := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
    radialSplit A ↔ ∀ u i,(A (A (A u))).val (.inl i)=
      -2*(A (A u)).val (.inl i)+(A u).val (.inl i)+2*u.val (.inl i) := by
  intro A
  rw [radial_split_iff_cubic]
  have pitch (u) (i : Fin 2) : (A u).val (.inr i)= -u.val (.inr i) := by
    simpa using pitched_operator_pitch_entries pos inj (G:=G) (H:=H) (k:=k) (l:=l) 0 rf u i
  constructor
  · intro h u i
    exact congrArg (fun v=>v.val (.inl i)) (h u)
  · intro h u
    apply Subtype.ext; funext i
    cases i with
    | inl j => exact h u j
    | inr j =>
      change (A (A (A u))).val (.inr j)= -2*(A (A u)).val (.inr j)+(A u).val (.inr j)+2*u.val (.inr j)
      simp only [pitch]; ring

end
end Ericksen.Plane.CylinderModes
