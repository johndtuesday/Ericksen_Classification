import AppendixJ.LabelJet

namespace Ericksen.AppendixJ
noncomputable section
set_option maxHeartbeats 1000000

def labelCoeff {A : Type*} [AddCommGroup A] (b : Fin 9 → A) (i j k : Fin 3) : A :=
  match i.val,j.val with
  | 0,1 => ![b 0,b 1,b 2] k
  | 0,2 => ![b 3,b 4,b 5] k
  | 1,2 => ![b 6,b 7,b 8] k
  | 1,0 => -(![b 0,b 1,b 2] k)
  | 2,0 => -(![b 3,b 4,b 5] k)
  | 2,1 => -(![b 6,b 7,b 8] k)
  | _,_ => 0

variable {A : Type} [CommRing A] [Algebra ℂ A]

def readSix (D : Fin 3 → Derivation ℂ A A) (b : Fin 9 → A) : Fin 6 → A :=
  selectSix fun i j => D i (b j)

/-- A frame in a differential algebra, with the explicit first jet.
The selected first and second derivatives are read from the frame. -/
structure LabelFrame (A : Type) [CommRing A] [Algebra ℂ A] where
  d : Fin 3 → ℂ
  simple : SimpleRuler (d 0) (d 1) (d 2)
  D : Fin 3 → Derivation ℂ A A
  b : Fin 9 → A
  first : ∀ i j, D i (b j) = labelJet d b (readSix D b) i j
  bracket : ∀ i j f, D i (D j f) - D j (D i f) = ∑ k, labelCoeff b i j k * D k f

def LabelFrame.q (F : LabelFrame A) := readSix F.D F.b

def LabelFrame.slots (F : LabelFrame A) : Fin 17 → A :=
  Fin.append (Fin.append F.b F.q) ![F.D 2 (F.q 0),F.D 2 (F.q 4)]

def LabelFrame.read (F : LabelFrame A) : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] A :=
  MvPolynomial.aeval F.slots

def LabelFrame.full (F : LabelFrame A) : Prop := Function.Surjective F.read

def LabelFrame.relations (F : LabelFrame A) := RingHom.ker F.read.toRingHom

theorem LabelFrame.simple_ratio (F : LabelFrame A) :
    labelRatio F.d ≠ 0 ∧ labelRatio F.d + 1 ≠ 0 := by
  have h := sub_ne_zero.mpr F.simple.bc
  refine ⟨div_ne_zero (sub_ne_zero.mpr F.simple.ab) h,?_⟩
  unfold labelRatio
  rw [div_add_one h,sub_add_sub_cancel]
  exact div_ne_zero (sub_ne_zero.mpr F.simple.ca.symm) h

end
end Ericksen.AppendixJ
