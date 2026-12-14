import Ericksen.CenteredStressDerivative
import Ericksen.CenteredTrialPressures
import Ericksen.PolarPlanarBalance

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Coordinate derivative of a finite sum of smooth stress divergences.
Both differentiations take place on the original Cartesian germ. -/
theorem sum_force_derivative {n:ℕ} (T:Fin n→V→Mat) {z:V}
    (sm:∀ l i j,ContDiffAt ℝ ∞ (fun y=>T l y i j) z) (k i:Fin 3) :
    pd k (fun y=>divergence (fun x=>∑ l,T l x) y i) z=
      ∑ l,pd k (fun y=>divergence (T l) y i) z := by
  have active (l:Fin n) (a b:Fin 3):∀ᶠ y in 𝓝 z,DifferentiableAt ℝ (fun x=>T l x a b) y:=
    (((sm l a b).of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)).mono fun _ h=>h.differentiableAt (by decide)
  have near : (fun y=>divergence (fun x=>∑ l,T l x) y i) =ᶠ[𝓝 z] fun y=>∑ l,divergence (T l) y i:=by
    filter_upwards [Filter.eventually_all.mpr fun l=>Filter.eventually_all.mpr fun j=>active l i j] with y d
    unfold divergence;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
    have eq:(fun x=>(∑ l,T l x) i j)=fun x=>∑ l,T l x i j:=by funext x;simp [Matrix.sum_apply]
    rw [eq,fderiv_sum (fun l _=>d l j),ContinuousLinearMap.sum_apply]
  rw [pd_congr near k]
  have diff (l:Fin n):DifferentiableAt ℝ (fun y=>divergence (T l) y i) z:=
    (show ContDiffAt ℝ ∞ _ z from ContDiffAt.sum (fun j _=>pd_smooth (sm l i j) j)).differentiableAt (by simp)
  unfold pd;rw [fderiv_sum (fun l _=>diff l),ContinuousLinearMap.sum_apply]

/-- A pressure balancing a sum of centered quadratic stresses gives the
symmetric Cartesian tensor of first-gradient readings. No pressure or
strain derivatives occur in the returned algebraic equations. -/
theorem centered_force_symmetry {n:ℕ} (u v:Fin n→V→ℝ) (B:Fin n→V→Mat) {z:V}
    (su:∀ l,ContDiffAt ℝ ∞ (u l) z) (sv:∀ l,ContDiffAt ℝ ∞ (v l) z)
    (sb:∀ l i j,ContDiffAt ℝ ∞ (fun x=>B l x i j) z)
    (zero:∀ l,u l z=0 ∧ v l z=0) {p:V→ℝ}
    (bal:pressureBalances (fun x=>∑ l,(u l x*v l x) • B l x) p z) :
    let A (k i:Fin 3):=∑ l,(pd k (u l) z*(B l z).mulVec (invariantGradient (v l) z) i+
      pd k (v l) z*(B l z).mulVec (invariantGradient (u l) z) i)
    ∀ k i,A k i=A i k := by
  intro A
  let T (l:Fin n) (x:V):=(u l x*v l x) • B l x
  have sm (l:Fin n) (i j:Fin 3):ContDiffAt ℝ ∞ (fun x=>T l x i j) z:=((su l).mul (sv l)).mul (sb l i j)
  have all (i j:Fin 3):ContDiffAt ℝ 2 (fun x=>(∑ l,T l x) i j) z:=by
    simp only [Matrix.sum_apply];exact (ContDiffAt.sum (fun l _=>sm l i j)).of_le (by decide)
  have read (k i:Fin 3):pd k (fun y=>divergence (fun x=>∑ l,T l x) y i) z=A k i:=by
    rw [sum_force_derivative T sm];apply Finset.sum_congr rfl;intro l _
    exact centered_divergence_reading (su l) (sv l) (sb l) (zero l).1 (zero l).2 i k
  intro k i
  exact (read k i).symm.trans ((Ericksen.Plane.Dilation.polar_balanced_force_closed all bal k i).trans (read i k))
end
end Ericksen.Variable
