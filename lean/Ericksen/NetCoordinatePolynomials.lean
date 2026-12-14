import Ericksen.PhysicalNetTransport
import Ericksen.NetLapseDerivatives
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The twelve ordinary-coordinate unknowns are the three positive Lamé
lengths followed by the six normalized bends and the three measured auxiliaries. -/
def netCoordinateState (L : Fin 3 → V → ℝ) (A C : ℝ) (y : V) : Fin 3 ⊕ Fin 9 → ℝ :=
  Sum.elim (fun j=>netLapse L j y)
    (netNineState (normalizedNetField L A C) (normalizedNetBends L A C) y)

/-- Polynomial entries for the logarithmic length-gradient rows in the
augmented state. Multiplication by the original bend scales undoes the
normalization before forming each linear combination. -/
def netCoordinateLogRow (A C : ℝ) (i j : Fin 3) : MvPolynomial (Fin 3 ⊕ Fin 9) ℝ :=
  let B := fun k : Fin 6=>(MvPolynomial.C (netBendScales A C k))*X (Sum.inr (Fin.castAdd 3 k))
  (![![B 5-B 3,-B 5,B 3],![B 4,B 1-B 4,-B 1],![-B 2,B 0,B 2-B 0]] : Fin 3 → Fin 3 → _) i j

/-- The 36 ordinary-coordinate velocities. The length factors remove
all variable denominators from the moving-frame equations. -/
def netCoordinateFields (A C : ℝ) (i : Fin 3) : Fin 3 ⊕ Fin 9 → MvPolynomial (Fin 3 ⊕ Fin 9) ℝ :=
  Sum.elim (fun j=>X (Sum.inl i)*X (Sum.inl j)*netCoordinateLogRow A C i j)
    (fun k=>X (Sum.inl i)*MvPolynomial.C (netDirectionScales A C i)*rename Sum.inr (netEvolutionFields i k))

/-- Evaluation recovers the actual unnormalized gradient matrix from the
first six bend slots of the augmented state. -/
theorem net_coordinate_log_reading (L : Fin 3→V→ℝ) {A C : ℝ} (ha : A≠0) (hc : C≠0) (y : V) (i j : Fin 3) :
    eval (netCoordinateState L A C y) (netCoordinateLogRow A C i j)=netLogRows (netBends L y) i j := by
  have restore (k : Fin 6) : netBendScales A C k * netCoordinateState L A C y (Sum.inr (Fin.castAdd 3 k))=netBends L y k := by
    have nz : netBendScales A C k≠0 := by
      fin_cases k; exact one_ne_zero; exact hc; exact one_ne_zero; exact ha; exact hc; exact ha
    simp only [netCoordinateState,Sum.elim_inr,netNineState,Fin.append_left,normalizedNetBends];field_simp
  let q (k : Fin 6) : MvPolynomial (Fin 3 ⊕ Fin 9) ℝ := MvPolynomial.C (netBendScales A C k)*X (Sum.inr (Fin.castAdd 3 k))
  let B := netBends L y
  have eq (k : Fin 6) : eval (netCoordinateState L A C y) (q k)=B k := by simpa [q,B] using restore k
  fin_cases i <;> fin_cases j
  · change eval _ (q 5-q 3)=B 5-B 3; simp only [map_sub,map_neg,eq]
  · change eval _ (-q 5)=-B 5; simp only [map_sub,map_neg,eq]
  · change eval _ (q 3)=B 3; simp only [map_sub,map_neg,eq]
  · change eval _ (q 4)=B 4; simp only [map_sub,map_neg,eq]
  · change eval _ (q 1-q 4)=B 1-B 4; simp only [map_sub,map_neg,eq]
  · change eval _ (-q 1)=-B 1; simp only [map_sub,map_neg,eq]
  · change eval _ (-q 2)=-B 2; simp only [map_sub,map_neg,eq]
  · change eval _ (q 0)=B 0; simp only [map_sub,map_neg,eq]
  · change eval _ (q 2-q 0)=B 2-B 0; simp only [map_sub,map_neg,eq]

/-- Every smooth augmented component has the stated ordinary directional
derivative at a physical point satisfying the determined frame equations. -/
theorem net_coordinate_partial {L : Fin 3→V→ℝ} {A C : ℝ} (ha : A≠0) (hc : C≠0) {y : V}
    (reg : ∀ j,ContDiffAt ℝ ∞ (L j) y) (vol : ∀ᶠ x in 𝓝 y,∑ j,L j x=0)
    (transport : ∀ i k,along (normalizedNetField L A C i)
      (fun x=>netNineState (normalizedNetField L A C) (normalizedNetBends L A C) x k) y =
      eval (netNineState (normalizedNetField L A C) (normalizedNetBends L A C) y) (netEvolutionFields i k))
    (i : Fin 3) (k : Fin 3 ⊕ Fin 9) :
    pd i (fun x=>netCoordinateState L A C x k) y = eval (netCoordinateState L A C y) (netCoordinateFields A C i k) := by
  cases k with
  | inl j =>
    change pd i (netLapse L j) y=_
    rw [net_pd_from_frame,net_lapse_first i j ((reg j).differentiableAt (by decide)),net_log_gradient reg vol]
    simp only [netCoordinateFields,Sum.elim_inl,map_mul,MvPolynomial.eval_X,net_coordinate_log_reading L ha hc]
    change _ = netLapse L i y*netLapse L j y*netLogRows (netBends L y) i j
    rw [mul_assoc]; rfl
  | inr k =>
    let S:=netNineState (normalizedNetField L A C) (normalizedNetBends L A C)
    have nz : netDirectionScales A C i≠0 := by fin_cases i;exact ha;exact hc;exact one_ne_zero
    have read := transport i k
    change fderiv ℝ (fun x=>S x k) y ((netDirectionScales A C i)⁻¹ • netFrameField L i y)=_ at read
    rw [map_smul,smul_eq_mul] at read
    have rate : netD L i (fun x=>S x k) y = netDirectionScales A C i * eval (S y) (netEvolutionFields i k) := by
      rw [←read]; dsimp only [netD,along]; field_simp
    change pd i (fun x=>S x k) y=_
    rw [net_pd_from_frame,rate]
    simp [netCoordinateFields,netCoordinateState,eval_rename,S,mul_assoc,Function.comp_def]
end
end Ericksen.OneTwist
