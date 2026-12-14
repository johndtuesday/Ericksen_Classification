import AppendixJ.PlusSpecialize
import AppendixJ.SweepLayout

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Sweep Filter Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Membership in this linear relation retains the whole quadratic jet
while comparing it to the desired polynomial only modulo I. -/
def compatible (I : Ideal (Poly 7)) : Submodule ℂ (Poly 7 × Poly 7) where
  carrier := {v | ∃ q : Poly 7, q.IsHomogeneous 2 ∧
    v.1 - q ∈ vars 7 ^ 3 ∧ q - v.2 ∈ I}
  zero_mem' := ⟨0,isHomogeneous_zero _ ℂ _,by simp⟩
  add_mem' := by
    rintro v w ⟨q,hq,x,y⟩ ⟨r,hr,z,t⟩
    refine ⟨q+r,hq.add hr,?_,?_⟩
    · rw [Prod.fst_add,add_sub_add_comm]; exact Ideal.add_mem _ x z
    · rw [Prod.snd_add,add_sub_add_comm]; exact I.add_mem y t
  smul_mem' := by
    rintro c v ⟨q,hq,x,y⟩
    refine ⟨c • q,(homogeneousSubmodule (Fin 7) ℂ 2).smul_mem c hq,?_,?_⟩
    · rw [Prod.smul_fst,← smul_sub,Algebra.smul_def]; exact Ideal.mul_mem_left _ _ x
    · rw [Prod.smul_snd,← smul_sub,Algebra.smul_def]; exact I.mul_mem_left _ y

theorem agree {I : Ideal (Poly 7)} {q p w : Poly 7} (h : q.IsHomogeneous 2)
    (hp : p-q ∈ vars 7^3) (hw : q-w ∈ I) : (p,w) ∈ compatible I := ⟨q,h,hp,hw⟩

theorem compare_at {a : ℂ} {p w : ℂ → Poly 7} {I : Ideal (Poly 7)}
    (f : Family a p) (g : Family a w)
    (h : ∀ᶠ t in 𝓝[≠] a, (p t,w t) ∈ compatible I) :
    ∃ q : Poly 7, q.IsHomogeneous 2 ∧ p a-q ∈ vars 7 ^ 3 ∧ q-w a ∈ I :=
  (f.pair g).specialize (compatible I) h

end
end Ericksen.AppendixJ.Plus
