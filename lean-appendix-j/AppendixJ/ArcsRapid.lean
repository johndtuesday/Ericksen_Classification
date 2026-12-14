import AppendixJ.ArcsVerify

namespace Ericksen.AppendixJ.ArcJet
open MvPolynomial Jet Section Radix Collision
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 280000
variable {s u : ℝ} {a : ℂ}

/-! Apply the same comparison after collecting the final coefficients
with the same arithmetic as the intermediate expressions. -/
def cleared (p : Bag) : Bool := p.ok && (Fast.clean p.data).isEmpty

theorem cleared_check {p : Bag} (h : cleared p = true) : p.check = true := by
  simp only [cleared,Fast.clean_eq,collect,Bool.and_eq_true,List.isEmpty_iff] at h
  have aux (s : Store) : ∀ l, returnTerms s l = [] → clear s = true ∧ l = [] := by
    induction s with
    | nil => exact fun l e => ⟨rfl,e⟩
    | tip l i w r il ir =>
      intro t e
      simp only [returnTerms] at e
      by_cases z : zeroTest w.num = true
      · simp only [z,↓reduceIte] at e
        obtain ⟨x,y⟩ := il _ e
        obtain ⟨u,v⟩ := ir _ y
        simp [clear,z,x,u,v]
      · simp [z] at e
  exact (Bool.and_eq_true _ _).mpr ⟨h.1,(aux _ _ h.2).1⟩

def quick (z : Fin 17 → Coeffs) (d : ℕ) (e : Expr) (r : Axial.Source) (v : Axial.Terms) :=
  cleared (((Short.run z e d).scale ⟨r.scale,0⟩).add (target v))

theorem quick_ok {z : Fin 17 → Coeffs} {d : ℕ} {e : Expr} {r : Axial.Source} {v : Axial.Terms}
    (h : quick z d e r v = true) : test z d e r v = true := cleared_check h

def initial (e : Expr) := cleared (Short.run start e 0) && cleared (Short.run start e 1)
def flat (r : Axial.Source) := initial (corrected r.index)
def second (r : Axial.Source) := test onLine 2 (corrected r.index) r r.quadratic
def smallCube (r : Axial.Source) := test onPlane 3 (corrected r.index) r
  [(137438953473,.mul (.mul (.c 2) .h) r.planeCoeff)]

theorem vanishes_twice (b : Place s u a) (r : Axial.Source) (ok : flat r = true) :
    difference a r.index ∈ vars 17^2 := by
  have j (n : ℕ) (hn : cleared (Short.run start (corrected r.index) n) = true) (z : Vector) :
      Polar.sample n z (difference a r.index) = 0 := by
    rw [Polar.sample,initial_cut]
    exact Bag.Gives.zero b.toRegular (Short.sound b.toRegular (start_ok a z) _ n) (cleared_check hn)
  simp only [flat,initial,Bool.and_eq_true] at ok
  have h := j 0 ok.1 0
  rw [Polar.degree_zero] at h
  have l : difference a r.index ∈ vars 17^1 := by
    simpa only [h,map_zero,sub_zero,pow_one] using Polar.at_origin (difference a r.index)
  exact (Polar.advance l).mpr (j 1 ok.2)

end
end Ericksen.AppendixJ.ArcJet
