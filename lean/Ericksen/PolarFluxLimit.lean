import Ericksen.PolarMeasuredRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- After division by the measured amplitude, bounded finite row sources
give homogeneous curl and both constant co-closure equations at each
interior point of a C² limit. Derivatives of the two densities are included. -/
theorem polar_raw_limit_laws {U b a c F ε a₀ c₀} (op : IsOpen U)
    (rows : PolarRawRows U b a c F ε a₀ c₀) (A : ℕ→ℝ)
    (small : Tendsto (fun n=>ε n/A n) atTop (𝓝 0)) {V : P→P}
    (cv : C2Converges (fun n x=>(A n)⁻¹ • b n x) V U)
    {x : P} (hx : x∈U) (dw : DifferentiableAt ℝ V x) :
    curl (phaseJac V x)=0 ∧ contraction a₀ (phaseJac V x)=0 ∧ contraction c₀ (phaseJac V x)=0 := by
  let v:=fun n x=>(A n)⁻¹ • b n x
  have db n:=((rows.jets 1).2.2.1.regular n x hx).differentiableAt le_rfl
  have dv n : DifferentiableAt ℝ (v n) x:=(db n).const_smul _
  have sa n:=proper_scaled_rows (b n) (a n) (A n)⁻¹ x (db n) (((rows.jets 1).1.regular n x hx).differentiableAt le_rfl)
  have sc n:=proper_scaled_rows (b n) (c n) (A n)⁻¹ x (db n) (((rows.jets 1).2.1.regular n x hx).differentiableAt le_rfl)
  have rem (i : Fin 3) : Tendsto (fun n=>(ε n/A n)*F n x i) atTop (𝓝 0):=
    proper_source_vanishes (((rows.jets 1).2.2.2.map op (ContinuousLinearMap.proj i)).values) hx small
  have cr : Tendsto (fun n=>curl (phaseJac (v n) x)) atTop (𝓝 0):=by
    apply (rem 0).congr;intro n;rw [(sa n).1,(rows.equations n x hx).1];ring
  have fp : Tendsto (fun n=>fluxDiv (a n) (v n) x) atTop (𝓝 0):=by
    apply (rem 1).congr;intro n;rw [(sa n).2,(rows.equations n x hx).2.1];ring
  have fm : Tendsto (fun n=>fluxDiv (c n) (v n) x) atTop (𝓝 0):=by
    apply (rem 2).congr;intro n;rw [(sc n).2,(rows.equations n x hx).2.2];ring
  have plus:=proper_row_limit op (rows.jets 2).1 rows.firstLimit cv hx dv dw cr fp
  have minus:=proper_row_limit op (rows.jets 2).2.1 rows.secondLimit cv hx dv dw cr fm
  exact ⟨plus.1,plus.2,minus.2⟩

/-- Local raw data on a tail, with an amplitude-normalized value bound.
The radius, tail index, finite symbols and signed residual coefficients can
vary between patches. Only the phase, scale and limiting symbols must agree. -/
def PolarMeasuredCover (U : Set P) (raw : ℕ→P→P) (ε A : ℕ→ℝ) (a₀ c₀ : Sym) : Prop :=
  ∀ x∈U,∃ R>0,closedBall x R⊆U ∧ ∃ (N : ℕ) (a c F : ℕ→P→Sym),
    PolarRawRows (ball x R) (fun n=>raw (n+N)) a c F (fun n=>ε (n+N)) a₀ c₀ ∧
    UniformValues (ball x R) (fun n y=>(A (n+N))⁻¹ • raw (n+N) y)

/-- A compact-set C² limit of a normalized connection inherits the full
physical balance on every patch, even when its starting index depends on the point. -/
theorem polar_cover_limit_laws {U raw ε A a₀ c₀} (cover : PolarMeasuredCover U raw ε A a₀ c₀)
    (small : Tendsto (fun n=>ε n/A n) atTop (𝓝 0)) {φ : ℕ→ℕ} (inc : StrictMono φ) {V : P→P}
    (conv : ∀ K : Set P,IsCompact K → K⊆U → C2Converges (fun n y=>(A (φ n))⁻¹ • raw (φ n) y) V K)
    {x : P} (hx : x∈U) (dw : DifferentiableAt ℝ V x) :
    curl (phaseJac V x)=0 ∧ contraction a₀ (phaseJac V x)=0 ∧ contraction c₀ (phaseJac V x)=0 := by
  obtain ⟨R,pr,sub,N,a,c,F,rows,_⟩:=cover x hx
  let σ:=fun n=>φ (n+N)
  let ψ:=fun n=>σ n-N
  have big n : n+N≤σ n:=inc.id_le _
  have sum n : ψ n+N=σ n:=Nat.sub_add_cancel ((Nat.le_add_left ..).trans (big n))
  have late : Tendsto ψ atTop atTop:=tendsto_atTop_mono (fun n=>by dsimp [ψ];have:=big n;omega) tendsto_id
  have measured:=polar_rows_reindex rows ψ late
  have ca:=phase_subsequence (conv _ (isCompact_closedBall x R) sub) (φ:=fun n=>n+N) (fun _ _ h=>Nat.add_lt_add_right h _)
  apply polar_raw_limit_laws isOpen_ball measured (fun n=>A (σ n)) _ _ (mem_ball_self pr) dw
  · simpa only [Function.comp_apply,sum] using (small.comp (inc.tendsto_atTop.comp (tendsto_add_atTop_nat N)) : Tendsto (fun n=>ε (σ n)/A (σ n)) atTop (𝓝 0))
  · simp only [Function.comp_apply,sum]
    exact ⟨ca.value.mono ball_subset_closedBall,ca.first.mono ball_subset_closedBall,ca.second.mono ball_subset_closedBall⟩

end
end Ericksen.Plane.Dilation
