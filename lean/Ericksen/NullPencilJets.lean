import Ericksen.NullPencilSpectrum
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- A principal contribution to the measured leaf metric before its
constant pencil denominator is applied. -/
def nullMetricNumerator (L : Fin 3 → V → ℝ) (K : PartialHomeomorph V V)
    (k i j : Fin 3) (y : V) :=
  (netLapse L k (K.symm y))^2*nullInverseColumn K i y k*nullInverseColumn K j y k

/-- Analyticity of each numerator follows from the physical log length
and two columns of the same analytic inverse. -/
theorem null_metric_numerator_analytic {L : Fin 3 → V → ℝ} {K : PartialHomeomorph V V} {y : V}
    (k i j : Fin 3) (reg : AnalyticAt ℝ (L k) (K.symm y)) (back : AnalyticAt ℝ K.symm y) :
    AnalyticAt ℝ (nullMetricNumerator L K k i j) y := by
  have col (m) : AnalyticAt ℝ (fun z=>nullInverseColumn K m z k) y :=
    ((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ V (basisVector m : V)).analyticAt _).comp back.fderiv)
  exact ((((reg.rexp'.comp back).pow 2).mul (col i)).mul (col j))

/-- The pencil and its variation admit the same two numerator fields.
Their scalar coefficients are rational in the shift. -/
theorem null_pencil_resolvents (L : Fin 3 → V → ℝ) (t : V) (K : PartialHomeomorph V V)
    (i j : Fin 3) (ε : ℝ) :
    let A:=nullMetricNumerator L K 0 i j;let B:=nullMetricNumerator L K 2 i j
    (fun y=>nullPencilMetric L t K i j y ε)=(fun y=>A y*(t 0+ε)⁻¹+B y*(t 2+ε)⁻¹) ∧
    nullPencilVariation L t K i j=(fun y=>A y*(-(t 0)⁻¹^2)+B y*(-(t 2)⁻¹^2)) := by
  dsimp only;constructor <;> funext y <;>
    simp only [nullPencilMetric,nullPencilVariation,nullDiagonalReading,nullMetricNumerator,poleLeafWeight,div_eq_mul_inv] <;> ring

/-- The measured leaf pencil depends jointly analytically on the developed
point and the pencil shift near zero when both horizontal gaps are nonzero. -/
theorem null_pencil_metric_joint_analytic {L : Fin 3 → V → ℝ} {t : V} {K : PartialHomeomorph V V} {y : V}
    (reg : ∀ i,AnalyticAt ℝ (L i) (K.symm y)) (back : AnalyticAt ℝ K.symm y)
    (n₀ : t 0≠0) (n₂ : t 2≠0) (i j : Fin 3) :
    AnalyticAt ℝ (fun u : V × ℝ=>nullPencilMetric L t K i j u.1 u.2) (y,0) := by
  have piece (k : Fin 3) (nz : t k≠0) :
      AnalyticAt ℝ (fun u : V × ℝ=>nullMetricNumerator L K k i j u.1*(t k+u.2)⁻¹) (y,0) := by
    have a := (null_metric_numerator_analytic k i j (reg k) back).comp (f:=Prod.fst) (analyticAt_fst (p:=(y,(0:ℝ))))
    have b : AnalyticAt ℝ (fun u : V × ℝ=>t k+u.2) (y,0) := analyticAt_const.add analyticAt_snd
    exact a.mul (b.inv (by simpa using nz))
  apply ((piece 0 n₀).add (piece 2 n₂)).congr
  exact .of_forall fun u => (congrFun (null_pencil_resolvents L t K i j u.2).1 u.1).symm

/-- A Cartesian derivative commutes with a two-term sum with scalar
coefficients constant in space, including at a zero coefficient. -/
theorem null_constant_linear_jet {A B : V → ℝ} {y : V} (a : DifferentiableAt ℝ A y)
    (b : DifferentiableAt ℝ B y) (u v : ℝ) (k : Fin 3) :
    pd k (fun z=>A z*u+B z*v) y=pd k A y*u+pd k B y*v := by
  have du : DifferentiableAt ℝ (fun z=>A z*u) y := a.mul_const u
  have dv : DifferentiableAt ℝ (fun z=>B z*v) y := b.mul_const v
  have zero (s : ℝ) : pd k (fun _ : V=>s) y=0 := by simp [pd]
  rw [(null_partial_rules du dv k).1,(null_partial_rules a (g:=fun _=>u) (differentiableAt_const _) k).2.2,
    (null_partial_rules b (g:=fun _=>v) (differentiableAt_const _) k).2.2,zero,zero];ring

/-- Differentiation in the pencil parameter commutes with a spatial
coordinate reading. This uses explicit rational coefficients and the
analytic numerator fields of the measured inverse chart. -/
theorem null_metric_spatial_variation {L : Fin 3 → V → ℝ} {t : V} {K : PartialHomeomorph V V} {y : V}
    (reg : ∀ i,AnalyticAt ℝ (L i) (K.symm y)) (back : AnalyticAt ℝ K.symm y)
    (a b i : Fin 3) (n₀ : t 0≠0) (n₂ : t 2≠0) :
    HasDerivAt (fun ε=>pd i (fun z=>nullPencilMetric L t K a b z ε) y)
      (pd i (nullPencilVariation L t K a b) y) 0 := by
  have da k := (null_metric_numerator_analytic k a b (reg k) back).differentiableAt
  have measured (ε : ℝ) := null_pencil_resolvents L t K a b ε
  simp_rw [(measured _).1,(measured 0).2,null_constant_linear_jet (da 0) (da 2)]
  have scalar (k : Fin 3) (nz : t k≠0) (u : ℝ) :
      HasDerivAt (fun s=>u*(t k+s)⁻¹) (u*(-(t k)⁻¹^2)) 0 := by
    have ne : t k+0≠0 := by simpa
    apply ((((hasDerivAt_id' (0:ℝ)).const_add (t k)).inv ne).const_mul u).congr_deriv
    simp [div_eq_mul_inv]
  exact (scalar 0 n₀ _).add (scalar 2 n₂ _)

/-- At zero shift the three independent developed metric entries are
constant on a neighborhood. Every first spatial derivative there vanishes. -/
theorem null_zero_shift_metric {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ} {K : PartialHomeomorph V V}
    (chart : isMovingMiddlePoleChart L t p Z K) :
    ∀ᶠ y in 𝓝 (K p),∀ i j : Fin 3,i≠0 → j≠0 →
      nullPencilMetric L t K i j y 0=basisVector i 1*basisVector j 2+basisVector i 2*basisVector j 1 ∧
      ∀ k,pd k (fun z=>nullPencilMetric L t K i j z 0) y=0 := by
  have val : ∀ᶠ y in 𝓝 (K p),∀ i j : Fin 3,i≠0 → j≠0 →
      nullPencilMetric L t K i j y 0=basisVector i 1*basisVector j 2+basisVector i 2*basisVector j 1 := by
    filter_upwards [null_inverse_pairings chart] with y pair
    intro i j hi hj;simpa only [nullPencilMetric,add_zero,poleLeafWeight] using pair.2 i j hi hj
  filter_upwards [eventually_eventually_nhds.mpr val] with y h
  intro i j hi hj
  refine ⟨h.self_of_nhds i j hi hj,fun k=>?_⟩
  have g := pd_congr (g:=fun _=>basisVector i 1*basisVector j 2+basisVector i 2*basisVector j 1)
    (h.mono fun _ e=>e i j hi hj) k
  simpa [pd] using g

/-- Both horizontal pencil weights remain regular and the measured
determinant stays negative on one joint neighborhood of the point and
zero shift. Thus the two-by-two inverse in the Christoffel formula is
the ordinary metric inverse there. -/
theorem null_pencil_regular_neighborhood {L : Fin 3 → V → ℝ} {t p : V} {Z : V → ℝ}
    {K : PartialHomeomorph V V} (chart : isMovingMiddlePoleChart L t p Z K)
    (reg : ∀ i,AnalyticAt ℝ (L i) p) (n₀ : t 0≠0) (n₂ : t 2≠0) :
    ∀ᶠ u : V × ℝ in 𝓝 (K p,0),let g:=fun i j=>nullPencilMetric L t K i j u.1 u.2
      t 0+u.2≠0 ∧ t 2+u.2≠0 ∧ g 1 1*g 2 2-(g 1 2)^2<0 := by
  have al (i) : AnalyticAt ℝ (L i) (K.symm (K p)) := by rw [K.left_inv chart.2.1];exact reg i
  let g (i j : Fin 3) := fun u : V × ℝ=>nullPencilMetric L t K i j u.1 u.2
  have c (i j) : ContinuousAt (g i j) (K p,0) :=
    (null_pencil_metric_joint_analytic al chart.2.2.2.1 n₀ n₂ i j).continuousAt
  have vals:= (null_zero_shift_metric chart).self_of_nhds
  have x : g 1 1 (K p,0)=0 := by simpa [g,basisVector] using (vals 1 1 (by decide) (by decide)).1
  have z : g 2 2 (K p,0)=0 := by simpa [g,basisVector] using (vals 2 2 (by decide) (by decide)).1
  have m : g 1 2 (K p,0)=1 := by simpa [g,basisVector] using (vals 1 2 (by decide) (by decide)).1
  have neg : g 1 1 (K p,0)*g 2 2 (K p,0)-(g 1 2 (K p,0))^2<0 := by rw [x,z,m];norm_num
  have gap (k : Fin 3) (nz : t k≠0) : ∀ᶠ u : V × ℝ in 𝓝 (K p,0),t k+u.2≠0 :=
    (show ContinuousAt (fun u : V × ℝ=>t k+u.2) (K p,0) from continuousAt_const.add continuous_snd.continuousAt).eventually_ne (by simpa using nz)
  exact (gap 0 n₀).and ((gap 2 n₂).and ((((c 1 1).mul (c 2 2)).sub ((c 1 2).pow 2)).eventually (gt_mem_nhds neg)))

end
end Ericksen.OneTwist
