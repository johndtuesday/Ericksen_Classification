import AppendixJ.ScaleRank

namespace Ericksen.AppendixJ
open Matrix
variable {K X : Type*} [Field K] {m : ℕ}
variable (S : ScaleAtlas K X m)

/-- Mixed products used to change one representative at a time. -/
def mixedCup (a : Fin m → X → Fin m → K) (x : Fin (m+1) → X) :
    Matrix (Fin m) (Fin m) K :=
  fun i => a i (x i.succ) - a i (x i.castSucc)

def logCorrection (b : X → Fin m → K) (x : X) : Fin m → K := b x ᵥ* S.M x

/-- A trace on top Čech cochains. Its values are needed only on the
displayed products. The boundary rule is Stokes for one exact factor
and m−1 closed logarithmic factors. The comparison of the uncorrected
trace with a positive intersection number is a geometric input. -/
structure ScaleTrace where
  trace : ((Fin (m+1) → X) → K) →+ K
  nonzero : trace (fun x => (mixedCup (fun _ => S.g) x).det) ≠ 0
  boundary : ∀ (b : Fin m → X → Fin m → K), (∀ i x j, b i x j ∈ S.O x) →
    ∀ (k : Fin m) (c : X → Fin m → K), (∀ x j, c x j ∈ S.O x) →
      trace (fun x => (mixedCup (Function.update
        (fun i => scaleForm S (b i)) k (logCorrection S c)) x).det) = 0

theorem mixed_cup_add (a : Fin m → X → Fin m → K) (i : Fin m)
    (b c : X → Fin m → K) (x : Fin (m+1) → X) :
    (mixedCup (Function.update a i (b+c)) x).det =
    (mixedCup (Function.update a i b) x).det + (mixedCup (Function.update a i c) x).det := by
  let M := mixedCup a x
  let d := fun f : X → Fin m → K => f (x i.succ) - f (x i.castSucc)
  have u (f) : mixedCup (Function.update a i f) x = M.updateRow i (d f) := by
    ext j k
    by_cases e : j = i <;> simp [M,d,mixedCup,updateRow_apply,e]
  have add : d (b+c) = d b + d c := by
    simp only [d,Pi.add_apply]
    abel
  rw [u,u,u,add,det_updateRow_add]

variable {S}

theorem trace_change_one (T : ScaleTrace S)
    (b : Fin m → X → Fin m → K) (reg : ∀ i x j, b i x j ∈ S.O x)
    (k : Fin m) :
    T.trace (fun x => (mixedCup (fun i => scaleForm S (b i)) x).det) =
    T.trace (fun x => (mixedCup (Function.update (fun i => scaleForm S (b i)) k S.g) x).det) := by
  let f := fun i => scaleForm S (b i)
  have E : (fun x => (mixedCup f x).det) =
      (fun x => (mixedCup (Function.update f k S.g) x).det) +
      (fun x => (mixedCup (Function.update f k (logCorrection S (b k))) x).det) := by
    funext x
    have e : Function.update f k (S.g + logCorrection S (b k)) = f :=
      Function.update_eq_self k f
    rw [Pi.add_apply,← mixed_cup_add,e]
  change T.trace (fun x => (mixedCup f x).det) = _
  rw [E,map_add,T.boundary b reg k (b k) (reg k),add_zero]

theorem trace_invariant (T : ScaleTrace S) (b : X → Fin m → K)
    (reg : ∀ x j, b x j ∈ S.O x) (s : Finset (Fin m)) :
    T.trace (fun x => (mixedCup (fun i => scaleForm S (if i ∈ s then b else 0)) x).det) =
    T.trace (fun x => (mixedCup (fun _ => S.g) x).det) := by
  induction s using Finset.induction with
  | empty =>
    have z : scaleForm S 0 = S.g := by ext; simp [scaleForm]
    simp [z]
  | @insert k s out ih =>
    let c := fun i => if i ∈ insert k s then b else 0
    have rc (i x j) : c i x j ∈ S.O x := by
      dsimp [c]; split
      · exact reg x j
      · exact (S.O x).zero_mem
    have eq : Function.update (fun i => scaleForm S (c i)) k S.g =
        fun i => scaleForm S (if i ∈ s then b else 0) := by
      funext i
      by_cases e : i = k
      · subst i; simp [out]; ext; simp [scaleForm]
      · simp [c,e]
    exact (trace_change_one T c rc k).trans (by rw [eq]; exact ih)

theorem scale_top_of_trace (T : ScaleTrace S) : ScaleTop S := by
  intro b r
  have e := trace_invariant T b r Finset.univ
  simp only [Finset.mem_univ,if_true] at e
  by_contra! z
  have zz : (fun x => (mixedCup (fun _ => scaleForm S b) x).det) = 0 := funext z
  rw [zz,map_zero] at e
  exact T.nonzero e.symm

end Ericksen.AppendixJ
