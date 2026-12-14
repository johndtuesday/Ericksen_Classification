import Ericksen.CentralResidualValues

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial
variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Polar projection and product rule for either input over square-zero coefficients. -/
theorem first_polar_jet (d : V) (u v : Fin 9 → FibreJet A) (s : Fin 27) :
    (firstPolar d u v s).fst=firstPolar d (fun j => (u j).fst) (fun j => (v j).fst) s ∧
    (firstPolar d u v s).snd=firstPolar d (fun j => (u j).snd) (fun j => (v j).fst) s+
      firstPolar d (fun j => (u j).fst) (fun j => (v j).snd) s := by
  simp only [firstPolar,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,(first_pair_jet ..).1,(first_pair_jet ..).2,true_and]
  abel

@[simp] theorem first_polar_zero_left (d : V) (u : Fin 9 → A) (s : Fin 27) : firstPolar d 0 u s=0 := by simp [firstPolar]
@[simp] theorem first_polar_zero_right (d : V) (u : Fin 9 → A) (s : Fin 27) : firstPolar d u 0 s=0 := by simp [firstPolar]

/-- Reconstruction of the time derivative of a spatial first-jet row
when the actual reconstructed velocities are used in the lower slots. -/
def spatialY (d : V) (x : Fin 17 → A) (a : Fin 3) (j : Fin 9) := fibreY d (x ∘ into17) (idx a j)

def spatialDY (d : V) (x : Fin 17 → A) (a m : Fin 3) (j : Fin 9) :=
  firstPolar d ((x ∘ into17) ∘ into15) (spatialY d x a) (idx m j)+
    row (nRow (ratio d) (idx m j)) (fun l => fibreE d x (idx a l))

private theorem y_on_jet (d : V) (u : Fin 15 → FibreJet A) (m : Fin 3) (j : Fin 9) :
    (fibreY d u (idx m j)).fst=fibreY d (fun k => (u k).fst) (idx m j) ∧
    (fibreY d u (idx m j)).snd=firstPolar d (fun k => (u (into15 k)).fst) (fun k => (u (into15 k)).snd) (idx m j)+
      row (nRow (ratio d) (idx m j)) (fun l => (u (qIndex l)).snd) := by
  simp only [fibreY,fibre_first_diagonal,(first_pair_jet ..).1,(first_pair_jet ..).2,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,(jet_row ..).1,(jet_row ..).2,Function.comp_apply,firstPolar]
  exact ⟨rfl,by abel⟩

/-- Extract the 81 upper third-stage rows with all product rules exposed.
The remaining eighteen are the literal q commutators. -/
theorem third_upper_polar (d : V) (x : Fin 17 → A) (u p : Fin 3) (k : Fin 9) :
    fibreK d x (Fin.castAdd 18 (idx u (idx p k : Fin 27) : Fin 81))=
    let X:=(x ∘ into17) ∘ into15
    let Y:=spatialY d x
    let Z:=spatialDY d x u
    firstPolar d (Y u) (Y (lo p)) (idx (hi p) k)+firstPolar d X (Z (lo p)) (idx (hi p) k)-
      (firstPolar d (Y u) (Y (hi p)) (idx (lo p) k)+firstPolar d X (Z (hi p)) (idx (lo p) k))-
      ∑ m : Fin 3,(Y u (idx p m)*Y m k+X (idx p m)*Z m k) := by
  simp only [fibreK,Fin.append_left,unpack_idx,fibre_r_polar,TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_sum,
    (first_polar_jet ..).2,(y_on_jet ..).1,(y_on_jet ..).2,TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul]
  dsimp only [spatialY,spatialDY,Function.comp_apply,fibreJet,TrivSqZeroExt.snd,TrivSqZeroExt.fst]
  simp only [fibreLow,into15,qIndex,Fin.append_left,Fin.append_right]
  congr 1; apply Finset.sum_congr rfl; intro j _
  let a:=x (into17 (into15 (idx p j)))
  let b:=spatialDY d x u j k
  let c:=spatialY d x j k
  let e:=spatialY d x u (idx p j)
  change a*b+c*e=e*c+a*b
  ring

/-- Values on the pure tau state. -/
def tauPoint {R : Type*} [Zero R] (t : Fin 2 → R) : Fin 17 → R := Fin.append (0 : Fin 15 → R) t

/-- The bracket slot velocity induced by a q velocity in a given direction. -/
def tauQ {R : Type*} [AddCommGroup R] [Module ℝ R] (r : ℝ) (t : Fin 2 → R) (a : Fin 3) (k : Fin 6) :=
  row (zRow r (idx a k)) t

private theorem row_zero' {n : ℕ} (b : Row n) : row b (fun _ => (0:A))=0 := by
  induction b with
  | nil => rfl
  | cons h b ih => obtain ⟨j,c⟩:=h; simp [row,ih]

/-- At a pure tau state all 27 first readings vanish and the six per-direction
second readings are the actual free-slot matrix applied to tau. -/
theorem tau_lower_values (d : V) (t : Fin 2 → A) (a : Fin 3) :
    spatialY d (tauPoint t) a=0 ∧ (fun j => fibreE d (tauPoint t) (idx a j))=tauQ (ratio d) t a := by
  have z : tauPoint t ∘ into17=0 := by funext i; simp [tauPoint,into17]
  have y (s : Fin 27) : fibreY d (0 : Fin 15 → A) s=0 := by
    change firstPair d (0 : Fin 9 → A) 0 s+row (nRow (ratio d) s) (fun _ => 0)=0
    simp [row_zero']
  have rv (s : Fin 27) : fibreR d (0 : Fin 15 → A) s=0 := by
    rw [fibre_r_polar]; simp only [y]; change firstPolar d (0 : Fin 9 → A) 0 _ - firstPolar d 0 0 _ - ∑ _ : Fin 3,(0:A)*0=0; simp
  constructor <;> funext j
  · rw [spatialY,z,y]; rfl
  · unfold fibreE; rw [z,show fibreR d (0 : Fin 15 → A)=fun _ => 0 from funext rv,row_zero',zero_add]; unfold tauQ; congr 1; funext k; simp [tauPoint,tIndex]

end
end Ericksen.Plane
