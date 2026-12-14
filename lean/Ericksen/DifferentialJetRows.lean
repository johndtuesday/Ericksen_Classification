import Ericksen.LinearJetRecovery
import Ericksen.ResidualCircuitValues

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A derivation of the coefficient algebra reads the second component of the
square-zero evaluation of any polynomial. -/
theorem derivative_jet_polynomial {n : ℕ} (D : Derivation ℝ A A) (x : Fin n → A) (P : Poly n) :
    D (aeval x P)=(aeval (fun j=>fibreJet (x j) (D (x j))) P).snd := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q h k => simp [h,k]
  | mul_X p j h =>
    simp only [map_mul,aeval_X,Derivation.leibniz,TrivSqZeroExt.snd_mul,smul_eq_mul,op_smul_eq_smul]
    rw [fibre_jet_value,h]
    rfl

/-- The polynomial push computes the derivative under any algebra derivation
when its coordinate velocities are the specified readings. -/
theorem derivative_jet_push {n m : ℕ} (D : Derivation ℝ A A) (e : Fin n → Fin m)
    (x : Fin m → A) (v : Fin n → Poly m) (P : Poly n)
    (vel : ∀ j,D (x (e j))=aeval x (v j)) :
    D (aeval (x ∘ e) P)=aeval x (Frame.push e P v) := by
  rw [derivative_jet_polynomial,fibre_jet_push]
  simp only [Function.comp_apply,vel]

/-- Direction-major array of algebraic first derivatives of any finite list of readings. -/
def algebraJet {n : ℕ} (D : Fin 3 → Derivation ℝ A A) (v : Fin n → A) (s : Fin (3*n)) : A :=
  let ij:=unpack (m:=3) (n:=n) s
  D ij.1 (v ij.2)

/-- Unpacking a direction-major algebraic jet recovers its specified directional derivative. -/
@[simp] theorem algebra_jet_idx {n : ℕ} (D : Fin 3 → Derivation ℝ A A) (v : Fin n → A)
    (i : Fin 3) (j : Fin n) : algebraJet D v (idx i j)=D i (v j) := by simp [algebraJet]

/-- Data needed to prolong the reconstructed bracket jet inside a real algebra.
The last two coordinates are the actual selected derivatives of q. -/
structure DifferentialFrameJet (d : V) (s : Fin 17 → A) (D : Fin 3 → Derivation ℝ A A) : Prop where
  first : ∀ i k,D i (s (into17 (into15 k)))=aeval (s ∘ into17) (Ypoly d (geometricRhs d) (idx i k))
  bracket : ∀ p z,D (lo p) (D (hi p) z)-D (hi p) (D (lo p) z)=
    ∑ m,s (into17 (into15 (idx p m)))*D m z
  tau : ∀ j,s (tIndex j)=algebraJet D (fun k=>s (into17 (qIndex k))) (tSlot j)

variable {d : V} {s : Fin 17 → A} {D : Fin 3 → Derivation ℝ A A}

/-- The commutator on the nine bracket generators forces all 27 second
equations for the algebraic derivatives of the six q readings. -/
theorem differential_second_rows (h : DifferentialFrameJet d s D) :
    secondRows (ratio d) (algebraJet D (fun k=>s (into17 (qIndex k)))) =
      fun j=>aeval (s ∘ into17) (Rpoly d (geometricRhs d) j) := by
  let x:=s ∘ into17
  let r:=geometricRhs d
  have dir (i j : Fin 3) (k : Fin 9) :
      D i (D j (s (into17 (into15 k)))) =
        aeval x (Frame.push into15 (firstPart d r (idx j k)) (fun l=>Ypoly d r (idx i l))) +
        row (nRow (ratio d) (idx j k)) (fun l=>D i (s (into17 (qIndex l)))) := by
    rw [h.first]
    change D i (aeval x (Ypoly d r (idx j k)))=_
    simp only [Ypoly,map_add,aeval_rename,fibre_eval_row,aeval_X]
    exact congrArg₂ (·+·) (derivative_jet_push (D i) into15 x _ _ (h.first i))
      (linear_jet_row (D i).toLinearMap _ _)
  funext a
  obtain ⟨⟨p,k⟩,rfl⟩:=(finProdFinEquiv (m:=3) (n:=9)).surjective a
  change secondRows _ _ (idx p k) = aeval _ (Rpoly _ _ (idx p k))
  have com:=h.bracket p (s (into17 (into15 k)))
  rw [dir,dir] at com
  simp only [h.first] at com
  simp only [secondRows,Rpoly,unpack_idx,algebra_jet_idx,map_sub,map_sum,map_mul,aeval_X,Function.comp_apply]
  dsimp only [x,r] at com
  linear_combination -com

/-- At the two spectral pivot units, every one of the eighteen q derivatives
is the corresponding E circuit polynomial. -/
theorem differential_second_evolution (sp : Spectrum d) (h : DifferentialFrameJet d s D) (j : Fin 18) :
    algebraJet D (fun k=>s (into17 (qIndex k))) j = aeval s (Epoly d (geometricRhs d) j) := by
  obtain ⟨nr,ng⟩:=ratio_units sp
  have eq:=congrFun (module_second_recovery _ nr ng (algebraJet D (fun k=>s (into17 (qIndex k))))) j
  rw [differential_second_rows h] at eq
  simpa only [secondSolve,Epoly,map_add,aeval_rename,fibre_eval_row,aeval_X,h.tau] using eq.symm

end
end Ericksen.Plane
