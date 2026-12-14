import Ericksen.OrbitPlacement

namespace Ericksen.Phase
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- In the source-horizontal basis the relative metric pencil has exactly
the block used by the phase theorem. The change of basis has determinant one. -/
theorem relative_determinant (K N : Sym) (U V d : ℝ) (α β : P) :
    (relativeBlock (horizontal N K d V (β-α)) (β-α) U V d).det =
    (orbitGram N V β-d • orbitGram K U α).det := by
  simp [det_fin_three,orbitGram,horizontal,relativeBlock]; ring

theorem material_spatial_pencil (F : Mat) (d : ℝ) (nz : F.det≠0) :
    (F.transpose*F-d • (1:Mat)).det=(F*F.transpose-d • (1:Mat)).det := by
  have eq : F*(F.transpose*F-d • (1:Mat))=(F*F.transpose-d • (1:Mat))*F := by
    simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]
  have det := congrArg Matrix.det eq
  rw [det_mul,det_mul,mul_comm _ F.det] at det
  exact mul_left_cancel₀ nz det

/-- A physical spatial eigenvalue forces the vanishing of the full relative
determinant in the actual source-horizontal coordinates, pointwise. -/
theorem placement_eigenvalue {S s t} (op : IsOpen S) (m : OrbitPlacement S s t)
    {x : P} (hx : x∈S) (ds : ContDiffAt ℝ 2 s.position x) (dt : DifferentiableAt ℝ t.position x)
    (us : s.speed x≠0) (ut : t.speed x≠0) (d : ℝ)
    (eigen : (spatialB m.chart (t.position x)-d • (1:Mat)).det=0) :
    (relativeBlock (horizontal (t.metric x) (s.metric x) d (t.speed x) (t.connection x-s.connection x))
      (t.connection x-s.connection x) (s.speed x) (t.speed x) d).det=0 := by
  let F := gradient m.chart.place (s.position x)
  let A := s.axes x
  let B := t.axes x
  have jac : chartJac m.forward.map (s.position x)=F := chartJac_eq ((m.forward.regular _ hx).differentiableAt (by norm_num))
  have cols : F*A=B := by rw [← jac]; exact placement_axes op m.forward hx ds dt
  have pos : F.det≠0 := (m.chart.oriented _ (m.inside x hx)).ne'
  have inv : (m.chart.inverse ⟨t.position x⟩).coords=s.position x := m.backward.section_map x hx
  have sing : (F.transpose*F-d • (1:Mat)).det=0 := by
    rw [material_spatial_pencil F d pos]; simpa only [spatialB,inv,F] using eigen
  have congruence : B.transpose*B-d • (A.transpose*A)=A.transpose*(F.transpose*F-d • (1:Mat))*A := by
    rw [← cols]; simp [transpose_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [relative_determinant,← axes_gram t x ut,← axes_gram s x us]
  change (B.transpose*B-d • (A.transpose*A)).det=0
  rw [congruence,det_mul,det_mul,sing,mul_zero,zero_mul]

theorem discr_scale (a : ℝ) (K : Sym) : discr (a • K)=a^2*discr K := by simp [discr]; ring

theorem flux_conformal (a μ V : ℝ) (K : Sym) (na : a≠0) :
    fluxSymbol (a*μ) V (a • K)=fluxSymbol μ V K := by
  by_cases nk : discr K=0
  · funext i; fin_cases i <;> simp [fluxSymbol,inverseForm,discr_scale,nk,Matrix.cons_val,Fin.succ]
  · funext i; fin_cases i <;> simp [fluxSymbol,inverseForm,discr_scale,Matrix.cons_val,Fin.succ] <;>
      field_simp [na,nk] <;> ring

private lemma dot_limit {a b : ℕ → V} {A B : V} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => dot (a n) (b n)) atTop (𝓝 (dot A B)) :=
  tendsto_finset_sum _ (fun j _ => (tendsto_pi_nhds.mp ha j).mul (tendsto_pi_nhds.mp hb j))

theorem ruler_velocity_limit {c q speed M L} (r : BasedRuler c q speed M L)
    (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) {x : P} (hx : x∈c.patch) :
    Tendsto (fun n => (r.sectionAt n).velocity x) atTop (𝓝 r.velocity) := by
  have ev : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have spin := ev.continuousAt.tendsto.comp (r.spin_limit.prodMk_nhds (r.displacement_limit x hx))
  simp only [OrbitSection.velocity_eq]
  simpa only [BasedRuler.sectionAt,zero_smul,add_zero] using r.base_limit.add (small.smul spin)

theorem ruler_speed_limit {c q speed M L} (r : BasedRuler c q speed M L)
    (small : Tendsto (fun n => (q n).δ) atTop (𝓝 0)) {x : P} (hx : x∈c.patch) :
    Tendsto (fun n => (r.sectionAt n).speed x) atTop (𝓝 (dot r.velocity r.velocity)) :=
  dot_limit (ruler_velocity_limit r small hx) (ruler_velocity_limit r small hx)

private lemma det_limit {K : ℕ → Sym} {A : Sym} (hk : Tendsto K atTop (𝓝 A)) :
    Tendsto (fun n => discr (K n)) atTop (𝓝 (discr A)) :=
  ((tendsto_pi_nhds.mp hk 0).mul (tendsto_pi_nhds.mp hk 2)).sub ((tendsto_pi_nhds.mp hk 1).pow 2)

/-- Positive orientation chooses the common area density rather than its
negative square root. The density has one conformal factor in two dimensions. -/
theorem density_limit {s : ℕ → OrbitSection} (x : P) (a U : ℝ) (K : Sym) (pa : 0<a)
    (nz : ∀ n, (s n).speed x≠0) (ori : ∀ᶠ n in atTop, 0≤(s n).density x)
    (u : Tendsto (fun n => (s n).speed x) atTop (𝓝 U))
    (k : Tendsto (fun n => (s n).metric x) atTop (𝓝 (a • K))) :
    Tendsto (fun n => (s n).density x) atTop (𝓝 (a*Real.sqrt (U*discr K))) := by
  have sq := Real.continuous_sqrt.continuousAt.tendsto.comp (u.mul (det_limit k))
  have eq : Real.sqrt (U*discr (a • K))=a*Real.sqrt (U*discr K) := by
    rw [discr_scale,show U*(a^2*discr K)=a^2*(U*discr K) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pa.le]
  rw [← eq]
  apply sq.congr'; filter_upwards [ori] with n hn
  change Real.sqrt ((s n).speed x*discr ((s n).metric x))=_
  rw [← density_square _ _ (nz n),Real.sqrt_sq hn]

theorem flux_limit {ρ v : ℕ → ℝ} {K : ℕ → Sym} {a μ V : ℝ} {G : Sym}
    (na : a≠0) (ng : discr G≠0) (hρ : Tendsto ρ atTop (𝓝 (a*μ)))
    (hv : Tendsto v atTop (𝓝 V)) (hk : Tendsto K atTop (𝓝 (a • G))) :
    Tendsto (fun n => fluxSymbol (ρ n) (v n) (K n)) atTop (𝓝 (fluxSymbol μ V G)) := by
  rw [← flux_conformal a μ V G na]
  have det : discr (a • G)≠0 := by rw [discr_scale]; exact mul_ne_zero (pow_ne_zero 2 na) ng
  have k := tendsto_pi_nhds.mp hk
  have den := det_limit hk
  have inv : Tendsto (fun n => inverseForm (K n)) atTop (𝓝 (inverseForm (a • G))) := by
    apply tendsto_pi_nhds.mpr; intro i; fin_cases i
    · exact (k 2).div den det
    · exact (k 1).neg.div den det
    · exact (k 0).div den det
  exact (hρ.mul hv).smul inv

end
end Ericksen.Phase
