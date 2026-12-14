import Ericksen.PolarDevelopedConnection
import Ericksen.PolarUnitSequences

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Euclidean length of the two transverse Cartesian components on the fixed
height plane. The comparison to the quotient norm on a tilted finite orbit
is a separate geometric assertion. -/
def polePlaneAmplitude (w : P) : ℝ := Real.sqrt ((w 0)^2+(w 1)^2)

/-- A measured upper bound on the physical length becomes a bound on the
squared normalized Cartesian covector. Equality at the measuring point
survives division by the strictly positive measured amplitude. -/
theorem pole_amplitude_squares (w : P) {A C : ℝ} (pA : 0<A) (pC : 0≤C)
    (bd : polePlaneAmplitude w≤C*A) :
    (((A⁻¹ • w : P) 0)^2+((A⁻¹ • w : P) 1)^2≤C^2) ∧
    (polePlaneAmplitude w=A → ((A⁻¹ • w : P) 0)^2+((A⁻¹ • w : P) 1)^2=1) := by
  have nn : 0≤polePlaneAmplitude w:=Real.sqrt_nonneg _
  have sq : (polePlaneAmplitude w)^2=(w 0)^2+(w 1)^2:=Real.sq_sqrt (by positivity)
  have eq : ((A⁻¹ • w : P) 0)^2+((A⁻¹ • w : P) 1)^2=(polePlaneAmplitude w)^2/A^2:=by
    rw [sq];simp [mul_pow,div_eq_mul_inv];ring
  rw [eq]
  constructor
  · rw [div_le_iff₀ (sq_pos_of_pos pA),←mul_pow];exact (sq_le_sq₀ nn (mul_nonneg pC pA.le)).mpr bd
  · intro h;rw [h,div_self (pow_ne_zero _ pA.ne')]

/-- Finite unnormalized balance data on each interior patch for a single
global physical field. No amplitude or normalized derivatives occur here. -/
def PoleRawCover (U : Set P) (raw : ℕ→P→P) (ε : ℕ→ℝ) (a₀ c₀ : Sym) : Prop :=
  ∀ x∈U,∃ R>0,closedBall x R⊆U ∧ ∃ (N : ℕ) (a c F : ℕ→P→Sym),
    PolarRawRows (ball x R) (fun n=>raw (n+N)) a c F (fun n=>ε (n+N)) a₀ c₀

/-- One physical bound on compact subdomains supplies the normalized value
hypothesis for all patches. Each compact set can have its own starting index. -/
theorem polar_complete_measured_cover {U raw ε A a₀ c₀}
    (rows : PoleRawCover U raw ε a₀ c₀)
    (bound : ∀ K : Set P,IsCompact K → K⊆U → ∃ B : ℝ,0≤B ∧
      ∀ᶠ n in atTop,∀ x∈K,‖(A n)⁻¹ • raw n x‖≤B) : PolarMeasuredCover U raw ε A a₀ c₀ := by
  intro p hp
  obtain ⟨R,pr,sub,N,a,c,F,r⟩:=rows p hp
  obtain ⟨B,pB,tail⟩:=bound _ (isCompact_closedBall p R) sub
  obtain ⟨J,cap⟩:=eventually_atTop.mp tail
  let σ:=fun n : ℕ=>n+J
  have data:=polar_rows_reindex r σ (tendsto_add_atTop_nat J)
  refine ⟨R,pr,sub,J+N,a ∘ σ,c ∘ σ,F ∘ σ,?_,B,pB,?_⟩
  · simpa only [σ,Function.comp_def,Nat.add_assoc] using data
  · intro n y hy;apply cap _ _ y (ball_subset_closedBall hy);omega

/-- A marked sequence of the actual developed connections cannot have
vanishing radius-to-amplitude ratio if its unnormalized balance charts have
the regular polar symbols and the dyadic physical bound holds locally uniformly.
The unit reading is derived at the original shell label and exact winding. -/
theorem pole_developed_record_exclusion {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (b : ℝ) (pb : 0<b) (z : ℕ→shellStrip) (θ : ℕ→ℝ) (k : ℕ→ℤ) {t : ℝ}
    (move : Tendsto θ atTop (𝓝 t)) (wind : ∀ n,θ n+(k n:ℝ)*(2*Real.pi)=(z n).val.2)
    (N : Matrix (Fin 2) (Fin 2) ℝ) (sym : N.transpose=N)
    (eig : ∃ s t : ℝ,0<s ∧ s<t ∧ ∀ v : ℝ,(N-v • (1:Matrix (Fin 2) (Fin 2) ℝ)).det=0 ↔ v=s ∨ v=t)
    (α β : ℝ) (nα : α≠0) (nβ : β≠0) :
    let δ:=fun n=>Real.sin (z n).val.1
    let h:=fun n=>Real.cos (z n).val.1
    let A:=fun n=>polePlaneAmplitude (poleDevelopedCartesian g (poleUnitLabel (z n)))
    let raw:=fun n=>poleDevelopedPhase g (δ n) (h n) (k n)
    let phys:=fun n x=>poleDevelopedCartesian g (poleZoomLabel (δ n) (h n) (k n) (sliceMap x))
    (∀ n,0<A n) →
    PoleRawCover (poleLogDisk b) raw δ (α • (![1,0,1]:Sym)) (β • (![N 1 1,-N 0 1,N 0 0]:Sym)) →
    (∃ C : ℝ,0≤C ∧ ∀ K : Set P,IsCompact K → K⊆poleLogDisk b →
      ∀ᶠ n in atTop,∀ x∈K,polePlaneAmplitude (phys n x)≤C*A n) →
    ¬Tendsto (fun n=>δ n/A n) atTop (𝓝 0) := by
  intro δ h A raw phys pa data ⟨C,pC,cap⟩ small
  let normalized:=fun n x=>(A n)⁻¹ • phys n x
  have read (n x) : (A n)⁻¹ • raw n x=poleLogCovector x (normalized n x):=pole_developed_phase_normalize .. 
  have pe n : 0<δ n:=Real.sin_pos_of_pos_of_lt_pi (z n).property.1.1 (z n).property.1.2
  have cover:=polar_complete_measured_cover (A:=A) data (by
    intro K compact sub;refine ⟨C*Real.exp b,mul_nonneg pC (Real.exp_pos _).le,?_⟩
    filter_upwards [cap K compact sub] with n bd x hx
    rw [read];exact (pole_log_covector_upper _ _ pC (pole_amplitude_squares _ (pa n) pC (bd x hx)).1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show x 0<b from sub hx).le) pC))
  refine polar_cartesian_obstruction pb N sym eig α β nα nβ raw δ A pa pe small cover normalized
    (fun x _=>Eventually.of_forall (fun n=>read n x)) ?_ θ move ?_
  · intro t;refine ⟨C,pC,?_⟩;intro l hl
    let x : P:=![l,t];have mem : x∈poleLogDisk b:=hl
    filter_upwards [cap {x} isCompact_singleton (singleton_subset_iff.mpr mem)] with n bd
    exact (pole_amplitude_squares _ (pa n) pC (bd x (mem_singleton _))).1
  · apply Eventually.of_forall;intro n
    let x : P:=![0,θ n]
    have label : poleZoomLabel (δ n) (h n) (k n) (sliceMap x)=poleUnitLabel (z n):=pole_zoom_unit_label _ _ _ (wind n)
    have size : polePlaneAmplitude (phys n x)=A n:=by dsimp only [phys];rw [label]
    exact ⟨read n x,(pole_amplitude_squares _ (pa n) zero_le_one (by rw [one_mul,size])).2 size⟩

end
end Ericksen.Plane.Dilation
