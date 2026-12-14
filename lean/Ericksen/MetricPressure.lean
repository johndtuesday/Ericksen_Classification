import Ericksen.NormalZoom

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility
noncomputable section

private lemma c2 (c : Chart) {x} (hx : x∈c.source) : ContDiffAt ℝ 2 (placed c) x :=
  (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)

private lemma measuredJac (c : Chart) {x} (hx : x∈c.source) :
    chartJac (placed c) x=gradient c.place x := chartJac_eq ((c2 c hx).differentiableAt (by norm_num))

private lemma entry {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => chartJac f z i j) x :=
  (((contDiffAt_pi.mp hf i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private lemma swap {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) (i j k : Fin 3) :
    partialD j (fun z => chartJac f z i k) x=partialD k (fun z => chartJac f z i j) x := by
  have cv := commutes_on_scalar (fun _ => basisVector k) (fun _ => basisVector j) (fun z => f z i) x
    (contDiffAt_pi.mp hf i) (differentiableAt_const _) (differentiableAt_const _)
  symm; simpa [chartJac,partialD,along,bracket,sub_eq_zero] using cv

private lemma dp {a b : Fin 3 → V → ℝ} {x : V}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ i, DifferentiableAt ℝ (b i) x) (j : Fin 3) :
    partialD j (fun z => ∑ i, a i z*b i z) x =
    ∑ i, (a i x*partialD j (b i) x+b i x*partialD j (a i) x) := by
  simp [partialD,fderiv_sum (fun i _ => (ha i).mul (hb i)),ContinuousLinearMap.sum_apply,fderiv_mul (ha _) (hb _)]

/-- Half the Cartesian squared norm of the actual coordinate Jacobian. -/
def gramEnergy (f : V → V) (x : V) := (∑ j, ∑ i, chartJac f x i j*chartJac f x i j)/2

/-- A twice differentiable Cartesian placement has differentiable Gram energy at the mark. -/
theorem gramEnergy_differentiableAt {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gramEnergy f) x := by
  unfold gramEnergy
  have h : DifferentiableAt ℝ (fun z => ∑ j, ∑ i, chartJac f z i j*chartJac f z i j) x :=
    DifferentiableAt.sum (fun j _ => DifferentiableAt.sum (fun i _ => (entry hf i j).mul (entry hf i j)))
  simpa only [div_eq_mul_inv] using h.mul (differentiableAt_const ((2:ℝ)⁻¹))

/-- The material stress divergence splits into the energy gradient and the
placement gradient contracted with its three Cartesian Laplacians. -/
theorem gram_divergence {f : V → V} {x : V} (hf : ContDiffAt ℝ 2 f x) (k : Fin 3) :
    divergence (pullMetric f) x k=partialD k (gramEnergy f) x+
      ∑ i, chartJac f x i k * vectorDiv (fun z => chartJac f z i) x := by
  let J := chartJac f
  have en (j) : DifferentiableAt ℝ (fun z => ∑ i, J z i j*J z i j) x :=
    DifferentiableAt.sum fun i _ => (entry hf i j).mul (entry hf i j)
  have energy : partialD k (gramEnergy f) x =
      (∑ j, ∑ i, (J x i j*partialD k (fun z => J z i j) x+J x i j*partialD k (fun z => J z i j) x))/2 := by
    let E := fun z => ∑ j, ∑ i, J z i j*J z i j
    have dE : DifferentiableAt ℝ E x := DifferentiableAt.sum (fun j _ => en j)
    have e : gramEnergy f = fun z => E z*(2:ℝ)⁻¹ := by funext z; exact div_eq_mul_inv _ _
    rw [e]
    simp only [partialD,fderiv_mul_const dE,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change (2:ℝ)⁻¹ * partialD k E x=_
    have e' : partialD k E x=∑ j, partialD k (fun z => ∑ i, J z i j*J z i j) x := by
      simp only [E,partialD,fderiv_sum (fun j _ => en j),ContinuousLinearMap.sum_apply]
    have part (j : Fin 3) : partialD k (fun z => ∑ i, J z i j*J z i j) x =
        ∑ i, (J x i j*partialD k (fun z => J z i j) x+J x i j*partialD k (fun z => J z i j) x) :=
      dp (fun i => entry hf i j) (fun i => entry hf i j) k
    rw [e',Finset.sum_congr rfl (fun j _ => part j)]; simp only [partialD]; ring
  have product (j) : partialD j (fun z => pullMetric f z k j) x=
      ∑ i, (J x i k*partialD j (fun z => J z i j) x + J x i j*partialD k (fun z => J z i j) x) := by
    change partialD j (fun z => ∑ i, J z i k*J z i j) x=_
    rw [dp (fun i => entry hf i _) (fun i => entry hf i _)]
    simp only [J,swap hf _ j k]
  change (∑ j,partialD j (fun z => pullMetric f z k j) x)=_
  simp only [product,energy,Finset.sum_add_distrib,vectorDiv,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => J x i k*partialD j (fun z => J z i j) x)]
  dsimp only [J]; ring

/-- For a locally volume-preserving placement, the row divergences of the
Cartesian placement Jacobian are the spatial divergence of B at its image. -/
theorem placement_laplacian (c : Chart) {x : V} (hx : x∈c.source)
    (vol : ∀ᶠ z in 𝓝 x, (gradient c.place z).det=1) (i : Fin 3) :
    vectorDiv (fun z => chartJac (placed c) z i) x=divergence (spatialB c) (placed c x) i := by
  let f := placed c
  let v := fun y : V => spatialB c y i
  have eq : piolaFlux f v =ᶠ[𝓝 x] fun z => chartJac f z i := by
    filter_upwards [vol,c.openSource.mem_nhds hx] with z det hz
    let F := gradient c.place z
    have inv : inverseCoord c (f z)=z := congrArg Material.coords (c.leftInv _ hz)
    have spec : spatialB c (f z)=F*F.transpose := by change _*_= _; rw [show (c.inverse ⟨f z⟩).coords=z from inv]
    have col (M : Mat) : M.mulVec (basisVector i)=M.transpose i := by funext j; simp [mulVec,dotProduct,basisVector]
    change (chartJac f z).adjugate.mulVec ((spatialB c (f z)) i)=_
    rw [measuredJac c hz,spec]
    change F.adjugate.mulVec ((F*F.transpose) i)=F i
    rw [show (F*F.transpose) i=(F*F.transpose).mulVec (basisVector i) by
      rw [col,transpose_mul,transpose_transpose],mulVec_mulVec,← Matrix.mul_assoc,adjugate_mul,det,one_smul,one_mul,col,transpose_transpose]
  have deriv : vectorDiv (piolaFlux f v) x=vectorDiv (fun z => chartJac f z i) x := by
    apply Finset.sum_congr rfl; intro j _
    have e : (fun z => piolaFlux f v z j) =ᶠ[𝓝 x] fun z => chartJac f z i j := eq.mono fun z h => congrFun h j
    exact DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) _
  rw [← deriv,piola_divergence (c2 c hx) (differentiableAt_pi.mpr (fun j =>
    ((strain_entries_smooth c _ (c.mapsTo _ hx) i j).1).differentiableAt (by simp))),
    measuredJac c hx,vol.self_of_nhds,one_mul]
  rfl

/-- A spatial B-pressure gives the material metric pressure p∘χ + |Dχ|²/2
on a genuine source germ under the original isochoricity hypothesis. -/
theorem material_metric_pressure (c : Chart) (iso : isochoric c) (p : V → ℝ)
    (bal : pressureBalances (spatialB c) p (c.place c.base).coords) :
    pressureBalances (pullMetric (placed c)) (fun x => p (placed c x)+gramEnergy (placed c) x) c.base.coords := by
  obtain ⟨N,op,hN,sub,volume⟩ := iso
  obtain ⟨M,om,hM,_,pull⟩ := pressure_pullback c (spatialB c) p bal
  filter_upwards [op.mem_nhds hN,om.mem_nhds hM] with x hx hm
  have df := c2 c (sub hx)
  have val : ∀ᶠ z in 𝓝 x, (gradient c.place z).det=1 := Filter.mem_of_superset (op.mem_nhds hx) volume
  have pr := pull x hm
  exact ⟨pr.1.add (gramEnergy_differentiableAt df),fun k => by
    change divergence (pullMetric (placed c)) x k=fderiv ℝ (fun z => (p ∘ placed c) z+gramEnergy (placed c) z) x (basisVector k)
    have hd : DifferentiableAt ℝ (p ∘ placed c) x := pr.1
    rw [gram_divergence df, fderiv_add hd (gramEnergy_differentiableAt df)]
    have pc (v : V) : fderiv ℝ (p ∘ placed c) x v=dot ((gradient c.place x).mulVec v) (divergence (spatialB c) (placed c x)) := pr.2 v
    simp only [ContinuousLinearMap.add_apply,placement_laplacian c (sub hx) val,pc,measuredJac c (sub hx)]
    simp [partialD,dot,mulVec,dotProduct,basisVector,add_comm]⟩

/-- In the actual inverse coordinates the pullback Gram is the adjugate of
the spatial strain at each point of unit volume. -/
theorem inverse_metric_at (c : Chart) {y : V} (hy : y∈c.target)
    (vol : (gradient c.place (inverseCoord c y)).det=1) :
    pullMetric (inverseCoord c) y=(spatialB c y).adjugate := by
  let F := gradient c.place (inverseCoord c y)
  let G := chartJac (inverseCoord c) y
  have hd := (c2 c (c.inverseMapsTo _ hy)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (inverseCoord c) y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have eq : placed c ∘ inverseCoord c =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (c.openTarget.mem_nhds hy) (fun z hz => congrArg Current.coords (c.rightInv z hz))
  have inv : G*F=1 := by
    apply mul_eq_one_comm.mp
    change Cartesian.jac (placed c) (inverseCoord c y)*chartJac (inverseCoord c) y=1
    rw [chartJac_eq hg,← Cartesian.jac_comp _ _ _ hd hg]
    ext a i; simp [Cartesian.jac,eq.fderiv_eq,basisVector,Matrix.one_apply,eq_comm]
  have adj : G=F.adjugate := by
    have e := congrArg (fun A : Mat => A*F.adjugate) inv
    have det : F.det=1 := vol
    simpa only [Matrix.mul_assoc,mul_adjugate,det,one_smul,mul_one,one_mul] using e
  change G.transpose*G=(F*F.transpose).adjugate
  rw [adj,adjugate_mul_distrib,adjugate_transpose]

theorem inverse_metric_pressure (c : Chart) (iso : isochoric c) (q : V → ℝ)
    (bal : pressureBalances (fun y => (spatialB c y).adjugate) q (c.place c.base).coords) :
    pressureBalances (pullMetric (inverseCoord c)) q (c.place c.base).coords := by
  obtain ⟨N,op,hN,_,vol⟩ := iso
  have hy := c.mapsTo _ c.hasBase
  have ct : ContinuousAt (inverseCoord c) (c.place c.base).coords :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).continuousAt
  have base : inverseCoord c (c.place c.base).coords=c.base.coords := congrArg Material.coords (c.leftInv _ c.hasBase)
  have nearN := ct.tendsto.eventually (base.symm ▸ op.mem_nhds hN)
  have eq : pullMetric (inverseCoord c) =ᶠ[𝓝 (c.place c.base).coords] fun y => (spatialB c y).adjugate := by
    filter_upwards [nearN,c.openTarget.mem_nhds hy] with y hn ht
    exact inverse_metric_at c ht (vol _ hn)
  filter_upwards [eventually_eventually_nhds.mpr eq,bal] with y h b
  refine ⟨b.1,fun i => Eq.trans ?_ (b.2 i)⟩
  apply Finset.sum_congr rfl; intro j _
  have row : (fun z => pullMetric (inverseCoord c) z i j) =ᶠ[𝓝 y] fun z => (spatialB c z).adjugate i j :=
    h.mono fun z hz => congrFun (congrFun hz i) j
  exact DFunLike.congr_fun (row.fderiv_eq (𝕜 := ℝ)) _

/-- The two Gram tensors used in the orbit proof both admit local Cartesian
pressures under the original incompressible predicate on a single chart. -/
theorem metric_pressures_of_incompressible (c : Chart) (inc : incompressible c) :
    ∃ p q : V → ℝ, pressureBalances (pullMetric (placed c)) p c.base.coords ∧
      pressureBalances (pullMetric (inverseCoord c)) q (c.place c.base).coords := by
  obtain ⟨p,q,h,k⟩ := Spectrum.linear_pressures c inc
  exact ⟨_,q,material_metric_pressure c inc.1 p h,inverse_metric_pressure c inc.1 q k⟩

end
end Ericksen.Phase
