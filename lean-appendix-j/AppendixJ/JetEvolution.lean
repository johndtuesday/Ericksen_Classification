import AppendixJ.JetTerminal

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
local notation "P" => MvPolynomial (Fin 17) ℂ

def velocity (d : Fin 3 → ℂ) (i : Fin 3) : Fin 17 → P :=
  point (labelJet d bx qx i) (second d bx qx tx i) (lastField d bx qx tx i)

def spatial (d : Fin 3 → ℂ) (i : Fin 3) : Derivation ℂ P P :=
  mkDerivation ℂ (velocity d i)

theorem spatial_X (d : Fin 3 → ℂ) (i : Fin 3) (j : Fin 17) :
    spatial d i (X j) = velocity d i j := by simp [spatial]

variable {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A)

theorem reading_b : F.read ∘ bx = F.b := by
  funext i
  simp [LabelFrame.read,LabelFrame.slots,bx]

theorem reading_q : F.read ∘ qx = F.q := by
  funext i
  simp [LabelFrame.read,LabelFrame.slots,qx]

theorem reading_t : F.read ∘ tx = endRead (gradients F) := by
  funext i
  simp only [LabelFrame.read,LabelFrame.slots,tx,aeval_X,Function.comp_apply,Fin.append_right]
  rfl

theorem read_first (i) : F.read ∘ labelJet F.d bx qx i = F.D i ∘ F.b := by
  funext k
  simp only [Function.comp_apply,map_jet,reading_b,reading_q,jets]

theorem read_second (i) : F.read ∘ second F.d bx qx tx i = F.D i ∘ F.q := by
  have eq := map_second F.read F.d bx qx tx
  rw [reading_b,reading_q,reading_t,second_actual] at eq
  exact congrFun eq i

theorem read_last (i) :
    F.read ∘ lastField F.d bx qx tx i = F.D i ∘ endRead (gradients F) := by
  funext j
  simp only [Function.comp_apply,map_last,reading_b,reading_q,reading_t,last_actual]

theorem read_velocity (i) : F.read ∘ velocity F.d i = F.D i ∘ F.slots := by
  change _ = F.D i ∘ point F.b F.q (endRead (gradients F))
  rw [velocity,point,point,map_join,map_join,map_join,map_join,read_first,read_second,read_last]

theorem read_spatial (i) (p : P) : F.read (spatial F.d i p) = F.D i (F.read p) := by
  have chain := quotient_polynomial_chain (AlgHom.id ℂ P) (spatial F.d i) p
  simp only [AlgHom.id_apply,spatial_X] at chain
  rw [chain,map_sum,quotient_polynomial_chain F.read (F.D i) p]
  apply Finset.sum_congr rfl
  intro k _
  have h : F.read (X k) = F.slots k := by simp [LabelFrame.read]
  rw [map_mul,h]
  exact congrArg (_ * ·) (congrFun (read_velocity F i) k)

theorem closed (i) {p : P} (hp : p ∈ F.relations) : spatial F.d i p ∈ F.relations := by
  change F.read p = 0 at hp
  change F.read _ = 0
  rw [read_spatial,hp,map_zero]

/-- All commutator defects vanish in the frame algebra. The six
used at cylinders are the special cases p = t₀,t₁. -/
def defect (d : Fin 3 → ℂ) (i j : Fin 3) (p : P) : P :=
  spatial d i (spatial d j p) - spatial d j (spatial d i p) -
    ∑ k, labelCoeff bx i j k * spatial d k p

theorem defect_needed (i j) (p : P) : defect F.d i j p ∈ F.relations := by
  change F.read _ = 0
  simp only [defect,map_sub,map_sum,map_mul,map_coeff,reading_b,read_spatial,F.bracket,sub_self]

end
end Ericksen.AppendixJ.Jet
