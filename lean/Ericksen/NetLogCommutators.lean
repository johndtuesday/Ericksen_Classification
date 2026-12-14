import Ericksen.OrthogonalNetFrame
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Linear combinations of the six bends giving the nine log-length derivatives. -/
def netLogRows (B : Vec 6) : Mat :=
  ![![B 5-B 3,-B 5,B 3],![B 4,B 1-B 4,-B 1],![-B 2,B 0,B 2-B 0]]

/-- Constant linear combinations in the log-gradient matrix commute with
directional differentiation of the actual smooth bend readings. -/
theorem net_log_row_derivative {L : Fin 3 → V → ℝ} {y : V} (reg : ∀ i,ContDiffAt ℝ ∞ (L i) y) (a i j : Fin 3) :
    netD L a (fun z=>netLogRows (netBends L z) i j) y=
      netLogRows (fun b=>netD L a (fun z=>netBends L z b) y) i j := by
  have sm (k : Fin 6):= (net_bends_smooth reg k).differentiableAt (by decide)
  let b:=fun (k : Fin 6) t=>netBends L t k
  have neg (k : Fin 6) : netD L a (fun t=> -b k t) y= -netD L a (b k) y := by simp [netD,along,fderiv_neg]
  have sub (i j : Fin 6) : netD L a (fun t=>b i t-b j t) y=netD L a (b i) y-netD L a (b j) y := by
    unfold netD along;rw [fderiv_sub (sm i) (sm j),ContinuousLinearMap.sub_apply]
  fin_cases i <;> fin_cases j
  exact sub 5 3
  exact neg 5
  rfl
  rfl
  exact sub 1 4
  exact neg 1
  exact neg 2
  rfl
  exact sub 2 0

/-- Apply each moving-frame commutator to each normalized log length.
The equality concerns derivatives on a genuine open germ, so the
pointwise gradient identities can be differentiated. -/
theorem net_log_commutators {L : Fin 3 → V → ℝ} {y : V}
    (near : ∀ᶠ t in 𝓝 y,(∀ i,ContDiffAt ℝ ∞ (L i) t) ∧ (∑ i,L i t)=0) (i j k : Fin 3) :
    let B:=netBends L y
    let D:=fun a b=>netD L a (fun t=>netBends L t b) y
    netLogRows (D i) j k-netLogRows (D j) i k=∑ m,coeff (netBracketSlots B) i j m*netLogRows B m k := by
  have reg:=near.self_of_nhds.1
  have rows (a b : Fin 3) : netD L a (L b)=ᶠ[𝓝 y] fun t=>netLogRows (netBends L t) a b := by
    filter_upwards [near,eventually_eventually_nhds.mpr near] with t h loc
    exact net_log_gradient h.1 (loc.mono fun _ u=>u.2) a b
  have eq (a b c : Fin 3) : along (netFrameField L a) (along (netFrameField L b) (L c)) y=
      netLogRows (fun k=>netD L a (fun z=>netBends L z k) y) b c := by
    change fderiv ℝ (netD L b (L c)) y _=_
    rw [(rows b c).fderiv_eq];exact net_log_row_derivative reg a b c
  have smooth (a : Fin 3) : ContDiffAt ℝ ∞ (netFrameField L a) y := (reg a).neg.exp.smul contDiffAt_const
  have h:=frame_comm (netFrameField L) (L k) y i j _ (net_bracket_expansion reg i j)
    ((reg k).of_le (by decide)) ((smooth i).differentiableAt (by decide)) ((smooth j).differentiableAt (by decide))
  simp only [eq] at h
  exact h.trans (Finset.sum_congr rfl fun m _=>congrArg (_*·) (rows m k).self_of_nhds)

/-- Three missing derivative differences in the six-row table, obtained
by inserting L₁, L₂, and L₃ in the cyclic bracket equations. -/
theorem net_three_derivative_differences {B : Vec 6} {D : Fin 3 → Vec 6}
    (comm : ∀ i j k,netLogRows (D i) j k-netLogRows (D j) i k=
      ∑ m,coeff (netBracketSlots B) i j m*netLogRows B m k) :
    D 0 4-(D 1 5-D 1 3)=B 4*(B 5-B 3)+B 5*B 4 ∧
    D 1 0-(D 2 1-D 2 4)=B 0*(B 1-B 4)+B 1*B 0 ∧
    D 2 3-(D 0 2-D 0 0)=B 3*(B 2-B 0)+B 2*B 3 := by
  refine ⟨?_,?_,?_⟩
  · simpa [Fin.sum_univ_three,coeff,netBracketSlots,netLogRows,idx,finProdFinEquiv] using comm 0 1 0
  · simpa [Fin.sum_univ_three,coeff,netBracketSlots,netLogRows,idx,finProdFinEquiv] using comm 1 2 1
  · have h:=comm 2 0 2
    simpa [Fin.sum_univ_three,coeff,netBracketSlots,netLogRows,idx,finProdFinEquiv,add_comm] using h
end
end Ericksen.OneTwist
