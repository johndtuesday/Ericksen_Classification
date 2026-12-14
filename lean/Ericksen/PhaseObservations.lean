import Ericksen.PhysicalPhase
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

namespace Ericksen.Phase
noncomputable section
open Filter Set Topology Metric Local
open scoped ContDiff

/-- Uniform convergence of a scalar observable and its full first and second
Cartesian label derivatives on the specified compact set. -/
structure ScalarC2Converges (f : ℕ → P → ℝ) (g : P → ℝ) (K : Set P) : Prop where
  value : TendstoUniformlyOn f g atTop K
  first : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) atTop K
  second : TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (f n))) (fderiv ℝ (fderiv ℝ g)) atTop K

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
private abbrev Graph (H : Type) := H × P × P
private abbrev Jac2 := P →L[ℝ] P
private def graphAt (h : H) (b : P → P) (z : P) : Graph H := (h,z,b z)
private def graphDer (J : Jac2) : P →L[ℝ] Graph H :=
  (0 : P →L[ℝ] H).prod ((ContinuousLinearMap.id ℝ P).prod J)
private def firstRead (F : Graph H → ℝ) (w : Graph H × Jac2) :=
  (fderiv ℝ F w.1).comp (graphDer w.2)

private theorem graph_deriv (h : H) {b : P → P} {z : P} (df : DifferentiableAt ℝ b z) :
    HasFDerivAt (graphAt h b) (graphDer (D b z)) z :=
  (hasFDerivAt_const h z).prodMk ((hasFDerivAt_id z).prodMk df.hasFDerivAt)

private theorem graphDer_smooth : ContDiff ℝ ∞ (graphDer (H:=H)) := by
  have pair {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] :
      ContDiff ℝ ∞ (fun t : (P →L[ℝ] A) × (P →L[ℝ] B) => t.1.prod t.2) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=P) (F:=A) (G:=B) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  exact (pair (A:=H) (B:=P×P)).comp (contDiff_const.prodMk ((pair (A:=P) (B:=P)).comp (contDiff_const.prodMk contDiff_id)))

private theorem firstRead_smooth {F : Graph H → ℝ} {w : Graph H × Jac2}
    (sm : ContDiffAt ℝ 2 F w.1) : ContDiffAt ℝ 1 (firstRead F) w :=
  ((sm.fderiv_right (m:=1) (by norm_num)).comp w contDiffAt_fst).clm_comp
    (((graphDer_smooth (H:=H)).of_le (by simp)).contDiffAt.comp w contDiffAt_snd)

private theorem observed_derivatives (h : H) (b : P → P) (z : P) (F : Graph H → ℝ)
    (sb : ContDiffAt ℝ 2 b z) (sf : ContDiffAt ℝ 2 F (graphAt h b z)) :
    let G:=graphAt h b; let A:=fun x => (G x,D b x)
    fderiv ℝ (F ∘ G) z=firstRead F (A z) ∧
      fderiv ℝ (fderiv ℝ (F ∘ G)) z=(fderiv ℝ (firstRead F) (A z)).comp ((graphDer (D b z)).prod (DD b z)) := by
  let G:=graphAt h b
  let A:=fun x => (G x,D b x)
  have dg:=graph_deriv h (sb.differentiableAt (by norm_num))
  have dg' := dg.continuousAt.tendsto.eventually (sf.eventually (by norm_num))
  have eq : fderiv ℝ (F ∘ G) =ᶠ[𝓝 z] firstRead F ∘ A := by
    filter_upwards [sb.eventually (by norm_num),dg'] with x sx sh
    exact ((sh.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (graph_deriv h (sx.differentiableAt (by norm_num)))).fderiv
  have db:=(sb.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have da:=dg.prodMk db.hasFDerivAt
  exact ⟨eq.self_of_nhds,eq.fderiv_eq.trans (((firstRead_smooth (w:=A z) sf).differentiableAt le_rfl).hasFDerivAt.comp z da).fderiv⟩

private theorem joint_const {E : Type} [NormedAddCommGroup E] {K : Set P} {u : ℕ → P → E} {e : E}
    (h : TendstoUniformlyOn u (fun _ => e) atTop K) {z} (hz : z∈K) :
    Tendsto (fun y : ℕ × P => u y.1 y.2) (atTop ×ˢ 𝓝[K] z) (𝓝 e) :=
  tendsto_const_nhds.congr_uniformity ((tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h.tendstoLocallyUniformlyOn) z hz)

private theorem uniform_of_joint {E : Type} [NormedAddCommGroup E] {K : Set P} (cp : IsCompact K)
    {u : ℕ → P → E} {v : P → E} (ct : ContinuousOn v K)
    (cv : ∀ z∈K,Tendsto (fun y : ℕ × P => u y.1 y.2) (atTop ×ˢ 𝓝[K] z) (𝓝 (v z))) :
    TendstoUniformlyOn u v atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cp).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  exact (((ct z hz).tendsto.comp tendsto_snd).prodMk_nhds (cv z hz)).mono_right (nhds_le_uniformity _)

/-- A twice differentiable scalar observation of the label, a convergent
finite parameter, and a phase converging in C² to a constant converges
with both full derivatives on every specified compact set. Smoothness of
the observation is needed only at the limiting graph. -/
theorem scalar_observation_C2 {K : Set P} (cp : IsCompact K) (p : ℕ → H) {p₀ : H} (lp : Tendsto p atTop (𝓝 p₀))
    (b : ℕ → P → P) {e : P} (cv : C2Converges b (fun _ => e) K)
    (reg : ∀ᶠ n in atTop,∀ z∈K,ContDiffAt ℝ 2 (b n) z)
    (F : H × P × P → ℝ) (smooth : ∀ z∈K,ContDiffAt ℝ 2 F (p₀,z,e)) :
    ScalarC2Converges (fun n z => F (p n,z,b n z)) (fun z => F (p₀,z,e)) K := by
  let g:=fun n => graphAt (p n) (b n)
  let g₀:=graphAt p₀ (fun _ => e)
  have sg (z) (hz : z∈K) : ContDiffAt ℝ 2 (F ∘ g₀) z :=
    (smooth z hz).comp z (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have atPoint (z) (hz : z∈K) :=
    observed_derivatives p₀ (fun _ => e) z F contDiffAt_const (smooth z hz)
  have fields (z) (hz : z∈K) :
      let l:Filter (ℕ × P):=atTop ×ˢ 𝓝[K] z
      Tendsto (fun y : ℕ × P => F (g y.1 y.2)) l (𝓝 (F (g₀ z))) ∧
      Tendsto (fun y : ℕ × P => fderiv ℝ (F ∘ g y.1) y.2) l (𝓝 (fderiv ℝ (F ∘ g₀) z)) ∧
      Tendsto (fun y : ℕ × P => fderiv ℝ (fderiv ℝ (F ∘ g y.1)) y.2) l (𝓝 (fderiv ℝ (fderiv ℝ (F ∘ g₀)) z)) := by
    let l:Filter (ℕ × P):=atTop ×ˢ 𝓝[K] z
    have L : Tendsto (fun y : ℕ × P => g y.1 y.2) l (𝓝 (g₀ z)) :=
      (lp.comp tendsto_fst).prodMk_nhds ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds (joint_const cv.value hz))
    have d1 : Tendsto (fun y : ℕ × P => D (b y.1) y.2) l (𝓝 (D (fun _ => e) z)) := by
      simpa [D] using joint_const (e:=(0:Jac2)) (by simpa [D] using cv.first) hz
    have d2 : Tendsto (fun y : ℕ × P => DD (b y.1) y.2) l (𝓝 (DD (fun _ => e) z)) := by
      simpa [DD,D] using joint_const (e:=(0:P →L[ℝ] Jac2)) (by simpa [DD,D] using cv.second) hz
    have A:=L.prodMk_nhds d1
    have sf:=smooth z hz
    have loc:=L.eventually (sf.eventually (by norm_num))
    have rb : ∀ᶠ y : ℕ × P in l,ContDiffAt ℝ 2 (b y.1) y.2 :=
      (reg.prod_mk self_mem_nhdsWithin).mono fun y h => h.1 _ h.2
    have eqs:= (rb.and loc).mono fun y h => observed_derivatives (p y.1) (b y.1) y.2 F h.1 h.2
    have dr:=firstRead_smooth (w:=(g₀ z,D (fun _ => e) z)) sf
    have db:=graphDer_smooth (H:=H) |>.continuous.continuousAt.tendsto.comp d1
    have pair : Continuous (fun w : (P →L[ℝ] Graph H) × (P →L[ℝ] Jac2) => w.1.prod w.2) :=
      (ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=P) (F:=Graph H) (G:=Jac2) ℝ).continuous
    have mat:=pair.continuousAt.tendsto.comp (db.prodMk_nhds d2)
    dsimp only
    refine ⟨sf.continuousAt.tendsto.comp L,?_,?_⟩
    · rw [(atPoint z hz).1]
      exact (dr.continuousAt.tendsto.comp A).congr' (eqs.mono fun y h => h.1.symm)
    · rw [(atPoint z hz).2]
      have df := (dr.fderiv_right (m:=0) (by norm_num)).continuousAt.tendsto.comp A
      exact ((continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp (df.prodMk_nhds mat)).congr' (eqs.mono fun y h => h.2.symm)
  exact ⟨uniform_of_joint cp (fun z hz => (sg z hz).continuousAt.continuousWithinAt) (fun z hz => (fields z hz).1),
    uniform_of_joint cp (fun z hz => ((sg z hz).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt) (fun z hz => (fields z hz).2.1),
    uniform_of_joint cp (fun z hz => (((sg z hz).fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt) (fun z hz => (fields z hz).2.2)⟩

end
end Ericksen.Phase
