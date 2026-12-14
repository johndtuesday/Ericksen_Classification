import AppendixJ.AxialLedger
import AppendixJ.SectionJets
import AppendixJ.CollisionQuartics

/-! A column may already include a coordinate multiplier. The two
lower orders must vanish on all seven coordinates. The fourth is read
only on the plane (for the mixed test) or its axes (for the second test). -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Radix
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

abbrev Y := Fin 7 → ℂ
abbrev Q := Poly 7
abbrev Region := ℂ → ℂ → Prop

def monomial (y : Y) := Minus.Sparse.mon (fun i => y (Fin.ofNat' 7 i)) 7
def binary (x t : ℂ) (k : ℕ) := x^k*t^(4-k)

structure Samples (a : ℂ) (region : Region) (p : Q) (r : Column) : Prop where
  two : ∀ y : Y, Polar.sample 2 y p = read a (monomial y) r.second
  three : ∀ y : Y, Polar.sample 3 y p = read a (monomial y) r.third
  four : ∀ x t, region x t →
    Polar.sample 4 (collisionPlane a x t) p = read a (binary x t) r.fourth

def Matches (J : Ideal Q) (a : ℂ) (region : Region) (r : Column) :=
  ∃ p : Q, p ∈ J ∧ p ∈ vars 7^2 ∧ Samples a region p r

variable {J : Ideal Q} {a : ℂ} {region : Region} {w : Packet}

theorem combine (h : ∀ z ∈ w, Matches J a region z.2) :
    ∃ p : Q, p ∈ J ∧ p ∈ vars 7^2 ∧
      (∀ y : Y, Polar.sample 2 y p = value a (monomial y) Column.second w) ∧
      (∀ y : Y, Polar.sample 3 y p = value a (monomial y) Column.third w) ∧
      ∀ x t, region x t →
        Polar.sample 4 (collisionPlane a x t) p = value a (binary x t) Column.fourth w := by
  induction w with
  | nil => exact ⟨0,J.zero_mem,Ideal.zero_mem _,by simp [value,Polar.sample]⟩
  | cons z w ih =>
    obtain ⟨u,ju,hu,e⟩ := h z List.mem_cons_self
    obtain ⟨p,jp,hp,p2,p3,p4⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    let b := z.1.read a 0
    refine ⟨C b*u+p,J.add_mem (J.mul_mem_left _ ju) jp,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) hp,?_,?_,?_⟩
    · intro y
      rw [Polar.sample_add,Polar.sample_scale,e.two,p2]
      rfl
    · intro y
      rw [Polar.sample_add,Polar.sample_scale,e.three,p3]
      rfl
    · intro x t ht
      rw [Polar.sample_add,Polar.sample_scale,e.four x t ht,p4 x t ht]
      rfl

/-- Package a homogeneous member of the actual fourth jet. In particular
the lower identities are polynomial identities before plane restriction. -/
theorem lift {K : Ideal (Poly 17)} (G : Reduction K collisionSlots.free)
    (h : ∀ z ∈ w, Matches (G.jet 3) a region z.2)
    (q : test Column.second w [] = true) (c : test Column.third w [] = true)
    {ans : Terms} (v : test Column.fourth w ans = true) :
    ∃ f : Q, (f.IsHomogeneous 4 ∧ f ∈ G.jet 3) ∧
      ∀ x t, region x t → eval (collisionPlane a x t) f = read a (binary x t) ans := by
  obtain ⟨p,hp,hi,b,d,e⟩ := combine h
  have h3 : p ∈ vars 7^3 := (Polar.advance hi).mpr fun y =>
    (b y).trans (checked a (monomial y) q)
  have h4 : p ∈ vars 7^4 := (Polar.advance h3).mpr fun y =>
    (d y).trans (checked a (monomial y) c)
  obtain ⟨f,hom,err,eq⟩ := Polar.leading h4
  refine ⟨f,⟨hom,G.discard 3 hp err⟩,?_⟩
  intro x t ht
  rw [eq,e x t ht,checked a _ v]

end
end Ericksen.AppendixJ.Axial
