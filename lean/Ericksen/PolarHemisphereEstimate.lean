import Ericksen.PolarSideRecords

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The sole balance-cover input for a specified sequence: choose one
subsequence, retain its exact windings, and supply the unnormalized local
balances with the two regular limiting symbols on the enlarged disk. -/
def PoleBalanceLimit {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (z : ℕ→shellStrip) : Prop :=
  ∃ (σ : ℕ→ℕ) (θ : ℕ→ℝ) (k : ℕ→ℤ) (a : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ),
    StrictMono σ ∧ Tendsto θ atTop (𝓝 a) ∧ (∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.2) ∧
    N.transpose=N ∧ (∃ s t : ℝ,0<s ∧ s<t ∧ ∀ v : ℝ,(N-v • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ v=s ∨ v=t) ∧
    α≠0 ∧ β≠0 ∧
    PoleRawCover (poleLogDisk (Real.log (3/2))) (fun n=>poleDevelopedPhase g (Real.sin (z (σ n)).val.1)
      (Real.cos (z (σ n)).val.1) (k n)) (fun n=>Real.sin (z (σ n)).val.1)
      (α • (![1,0,1]:Sym)) (β • (![N 1 1,-N 0 1,N 0 0]:Sym))

/-- A single subsequence carrying the two finite balance symbols rules out
vanishing radius divided by actual amplitude for a dyadically controlled shell
sequence. Exact transport gives the disk bound simultaneously for every angle. -/
theorem pole_shell_record_impossible {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (law : PoleShellAmplitudeLaw g) (e : ℝ) (pole : e=0 ∨ e=Real.pi)
    (z : ℕ→poleSide e) (s : ℕ→ℝ)
    (toward : Tendsto (fun n=>(z n).val.val.1) atTop (𝓝 e))
    (reach : ∀ n,poleSideRadius (z n)≤s n) (amp : ∀ n,0<poleSideReading g (z n))
    (nearby : ∀ n (w : poleSide e),poleSideRadius w≤2*s n → poleSideReading g w≤4*poleSideReading g (z n))
    (balance : PoleBalanceLimit g (fun n=>(z n).val)) :
    ¬Tendsto (fun n=>poleSideRadius (z n)/poleSideReading g (z n)) atTop (𝓝 0) := by
  obtain ⟨σ,θ,k,a,N,α,β,ms,ct,wind,sym,eig,nα,nβ,rows⟩:=balance
  let Z:=fun n=>(z (σ n)).val
  let r:=fun n=>Real.sin (Z n).val.1
  let h:=fun n=>Real.cos (Z n).val.1
  let A:=fun n=>poleShellReading g (Z n)
  have ht : Tendsto (fun n=>|h n|) atTop (𝓝 1):=by
    have eq : |Real.cos e|=1:=by rcases pole with rfl|rfl <;> simp
    rw [←eq];exact (Real.continuous_cos.continuousAt.tendsto.comp (toward.comp ms.tendsto_atTop)).abs
  have disk:=pole_dyadic_disk_amplitude g law r h (s ∘ σ) A k
    (fun n=>Real.sin_pos_of_pos_of_lt_pi (Z n).property.1.1 (Z n).property.1.2) (fun n=>reach _) ht (by
      intro n w sign small
      let u : poleSide e:=⟨w,pole_side_of_same_height (z (σ n)).property sign⟩
      exact nearby (σ n) u small)
  have no:=pole_developed_record_exclusion g (Real.log (3/2)) (Real.log_pos (by norm_num)) Z θ k ct wind N sym eig α β nα nβ
    (fun n=>amp _) rows ⟨8,by norm_num,fun K _ sub=>disk.mono (fun _ bd x hx=>bd x (sub hx))⟩
  intro small;exact no (small.comp ms.tendsto_atTop)

/-- Uniform linear phase envelope on one whole lifted hemisphere. The
spectrum supplies bounded shell values; the finite similarity supplies the
disk bound. Only the unnormalized two-symbol balance subsequence is assumed
from the polar geometry for sequences approaching this end. -/
theorem pole_hemisphere_linear_estimate {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (sc : c.sourceCenter=0) (cd : c.spatial.field q=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (e : ℝ) (pole : e=0 ∨ e=Real.pi)
    (balances : ∀ z : ℕ→shellStrip,Tendsto (fun n=>(z n).val.1) atTop (𝓝 e) → PoleBalanceLimit g z) :
    ∃ C : ℝ,∀ s∈Ioc (0:ℝ) 1,poleEnvelope (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e) s≤C*s := by
  obtain ⟨B,_,allB⟩:=pole_shell_uniform_bound pos
  have law:=pole_developed_shell_amplitude pos inj g sc cd ort det spin (fun z=>(phys z).1)
  by_contra! unb
  obtain ⟨j,z,_,small,ratio,rec⟩:=pole_envelope_zoom (@poleSideRadius e) (@poleSideReading _ _ _ _ _ _ g e)
    (fun _=>Real.sqrt_nonneg _) (fun z _ _=>allB g sc cd ort det spin phys z.val) unb
  have rad : Tendsto (fun n=>poleSideRadius (z n)) atTop (𝓝 0):=squeeze_zero (fun n=>(rec n).1.le) (fun n=>(rec n).2.1) small
  have near:=pole_side_toward pole z rad
  apply pole_shell_record_impossible g law e pole z (fun n=>poleDyadic (j n)) near (fun n=>(rec n).2.1)
    (fun n=>(rec n).2.2.1) _ (balances _ near) ratio
  intro n w hw
  have p:=Real.sin_pos_of_pos_of_lt_pi w.val.property.1.1 w.val.property.1.2
  exact (div_le_iff₀ (rec n).2.2.1).mp ((rec n).2.2.2.2 w p hw).2

end
end Ericksen.Plane.Dilation
