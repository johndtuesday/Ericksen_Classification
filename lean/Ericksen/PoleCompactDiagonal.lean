import Ericksen.PoleObservationDerivatives

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A countable family of eventual conditions for the fixed zoom ultrafilter
is eventually satisfied by one strictly increasing ordinary subsequence. -/
theorem pole_countable_diagonal {ι : Type*} [Encodable ι] (P : ι→ℕ→Prop)
    (ev : ∀ i,∀ᶠ n in (bracketZoomFilter : Filter ℕ),P i n) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ i,∀ᶠ n in atTop,P i (φ n) := by
  classical
  let Q (k n : ℕ):=∀ i,Encodable.decode (α:=ι) k=some i → P i n
  have one (k) : ∀ᶠ n in (bracketZoomFilter : Filter ℕ),Q k n:=by
    cases h : Encodable.decode (α:=ι) k with
    | none => exact Eventually.of_forall fun n i e=>by simp [h] at e
    | some i => filter_upwards [ev i] with n hn j eq;simpa [h] using (show P j n by simpa [Option.some.inj (h.symm.trans eq)] using hn)
  have fin (k : ℕ) : ∀ᶠ n in (bracketZoomFilter : Filter ℕ),∀ j≤k,Q j n:=by
    induction k with
    | zero => filter_upwards [one 0] with n hn j hj;simpa only [Nat.le_zero.mp hj] using hn
    | succ k ih => filter_upwards [ih,one (k+1)] with n hh hn j hj;rcases Nat.le_succ_iff.mp hj with h|h;exact hh j h;exact h ▸ hn
  have chooseN (k L : ℕ) : ∃ n,L<n ∧ ∀ j≤k,Q j n:=by
    have gt : ∀ᶠ n in (bracketZoomFilter : Filter ℕ),L<n:=(Ultrafilter.of_le atTop) (eventually_gt_atTop L)
    exact (gt.and (fin k)).exists
  choose N hn hit using chooseN
  let φ : ℕ→ℕ:=Nat.rec (N 0 0) (fun k n=>N (k+1) n)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun n=>hn _ _),?_⟩
  intro i
  filter_upwards [eventually_ge_atTop (Encodable.encode i)] with n ge
  have h : ∀ j≤n,Q j (φ n):=by cases n with
                                 | zero => exact hit 0 0
                                 | succ n => exact hit (n+1) (φ n)
  exact h _ ge i (Encodable.encodek i)

/-- Locally uniform convergence of every tensor derivative along the common
zoom filter yields a single ordinary subsequence with uniform convergence of
all words on every compact subset of the whole label space. -/
theorem pole_smooth_subsequence (T : ℕ→V→(Fin 3→V)) (L : V→(Fin 3→V))
    (conv : ∀ w,TendstoLocallyUniformlyOn (fun n=>poleTensorWord w (T n)) (poleTensorWord w L)
      (bracketZoomFilter : Filter ℕ) univ) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ K : Set V,IsCompact K → ∀ w,
      TendstoUniformlyOn (fun n=>poleTensorWord w (T (φ n))) (poleTensorWord w L) atTop K := by
  let P (t : ℕ×List (Fin 3)×ℕ) n:=∀ x∈closedBall (0:V) (t.1:ℝ),
    dist (poleTensorWord t.2.1 L x) (poleTensorWord t.2.1 (T n) x)<1/((t.2.2:ℝ)+1)
  have ev (t) : ∀ᶠ n in (bracketZoomFilter : Filter ℕ),P t n:=by
    have c:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:V) (t.1:ℝ))).mp
      ((conv t.2.1).mono (subset_univ _))
    exact Metric.tendstoUniformlyOn_iff.mp c _ (by positivity)
  obtain ⟨φ,mono,allP⟩:=pole_countable_diagonal P ev
  refine ⟨φ,mono,?_⟩;intro K cp w
  obtain ⟨R,sub⟩:=cp.isBounded.subset_closedBall (0:V)
  obtain ⟨j,hj⟩:=exists_nat_gt R
  rw [Metric.tendstoUniformlyOn_iff];intro ε pe
  obtain ⟨k,hk⟩:=exists_nat_one_div_lt pe
  filter_upwards [allP (j,w,k)] with n hn x hx
  exact (hn x (closedBall_subset_closedBall hj.le (sub hx))).trans hk

end
end Ericksen.Plane.Dilation
