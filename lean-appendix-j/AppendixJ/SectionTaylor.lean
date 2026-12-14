import AppendixJ.SectionJets

namespace Ericksen.AppendixJ.Section
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {n m : ℕ} {K : Ideal (Poly n)} {free : Fin m → Fin n}

/-- Construct a reduction from first order data alone. The witnesses
are polynomial combinations of the ambient equations and the cuts. -/
theorem reduction_of_linear (T : Fin n → Poly m) (zero : ∀ i, T i ∈ vars m)
    (solve : ∀ i, X i - bind₁ (X ∘ free) (T i) ∈ K ⊔ vars n^2) :
    ∃ G : Reduction K free, G.tangent = T := by
  choose p ep w ew eq using fun i => Submodule.mem_sup.mp (solve i)
  refine ⟨⟨T,w,zero,ew,?_⟩,rfl⟩
  intro i
  rw [← eq i,add_sub_cancel_right]
  exact ep i

variable {K : Ideal (Poly 17)} {U : FixedAngleInput} {a : ℂ}

/-- All equations here are in polynomial rings on 17 or 7 variables.
The conic and cubic are required on the tilt plane only after the
respective initial forms have been obtained on the full free space. -/
def CubicData (K : Ideal (Poly 17)) (U : FixedAngleInput) (a : ℂ) : Prop :=
  ∃ (G : Reduction K collisionSlots.free), ∃ Q f g, TiltIdentities U a Q f g ∧
    (∀ p ∈ Q ∪ {f}, p.IsHomogeneous 2 ∧ p ∈ G.jet 1) ∧
    g.IsHomogeneous 3 ∧ g ∈ G.jet 2

def QuarticData (K : Ideal (Poly 17)) (a : ℂ) : Prop :=
  ∃ (G : Reduction K collisionSlots.free), ∃ Q f g k, CollisionIdentities a Q f g k ∧
    (∀ p ∈ Q, p.IsHomogeneous 2 ∧ p ∈ G.jet 1) ∧
    ∀ p ∈ ({f,g,k} : Set _), p.IsHomogeneous 4 ∧ p ∈ G.jet 3

variable {B : Type*} [CommRing B] [Algebra ℂ B] {M : Ideal B} {z : Fin 17 → B}
    (center : Ideal.span (Set.range z) ≤ M) (kill : K ≤ RingHom.ker (aeval z))
include center kill

theorem free_estimate (G : Reduction K collisionSlots.free) :
    ∃ P : Matrix (Fin 7) (Fin 7) B, IsUnit P.det ∧
      ∀ i, P.mulVec (z ∘ collisionSlots.solved) i ∈
        Ideal.span (Set.range (z ∘ collisionSlots.free)) ⊔ M * Ideal.span (Set.range z) := by
  refine ⟨1,by simp,fun i => ?_⟩
  rw [Matrix.one_mulVec]
  exact G.linear (fun j => Ideal.subset_span (Set.mem_range_self j))
    kill center (collisionSlots.solved i)

theorem CubicData.specialize (data : CubicData K U a) : IndependentRows U a z M := by
  obtain ⟨G,Q,f,g,tilts,quadratics,cub⟩ := data
  have mem (i) : z i ∈ Ideal.span (Set.range z) := Ideal.subset_span (Set.mem_range_self i)
  refine ⟨free_estimate center kill G,Q,f,g,tilts,?_,cub.1,G.error mem kill center cub.2⟩
  intro p hp
  exact ⟨(quadratics p hp).1,G.error mem kill center (quadratics p hp).2⟩

theorem QuarticData.specialize (data : QuarticData K a) : CollisionRows a z M := by
  obtain ⟨G,Q,f,g,k,tilts,quadratics,quartics⟩ := data
  have mem (i) : z i ∈ Ideal.span (Set.range z) := Ideal.subset_span (Set.mem_range_self i)
  refine ⟨free_estimate center kill G,Q,f,g,k,tilts,?_,?_⟩
  · intro p hp
    exact ⟨(quadratics p hp).1,G.error mem kill center (quadratics p hp).2⟩
  · intro p hp
    exact ⟨(quartics p hp).1,G.error mem kill center (quartics p hp).2⟩

end
end Ericksen.AppendixJ.Section
