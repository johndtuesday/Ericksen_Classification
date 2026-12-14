import Ericksen.CommonBox

namespace Ericksen.Phase
open Filter Set Topology Matrix Metric Ericksen.Local Ericksen.Frame
noncomputable section

private def orbitPencilDet (d : ℝ) (z : (Sym × ℝ × P) × (Sym × ℝ × P)) :=
  (orbitGram z.2.1 z.2.2.1 z.2.2.2-d • orbitGram z.1.1 z.1.2.1 z.1.2.2).det

private lemma pencil_continuous (d : ℝ) : Continuous (orbitPencilDet d) := by
  unfold orbitPencilDet
  apply Continuous.matrix_det
  apply continuous_pi; intro i; apply continuous_pi; intro j
  fin_cases i <;> fin_cases j <;> simp [orbitGram] <;> fun_prop

private lemma limiting_pencil (a u v d : ℝ) (K N : Sym) :
    orbitPencilDet d ((a • K,u,0),(a • N,v,0))=a^2*discr (N-d • K)*(v-d*u) := by
  simp [orbitPencilDet,orbitGram,det_fin_three,discr]; ring

/-- The limiting horizontal pencil vanishes at every fixed physical
spectral value different from the limiting orbit-speed ratio. -/
theorem MatchedDevelopment.transverse_root {c s t} (w : MatchedDevelopment c s t)
    (rpos : 0<c.radius) (hs : SectionMargins c.patch s) (ht : SectionMargins c.patch t)
    (d : ℝ) (different : dot w.target.velocity w.target.velocity-d*dot w.source.velocity w.source.velocity≠0)
    (spec : ∀ n, ∀ᶠ y in 𝓝 (placed (w.patches n).chart (w.patches n).chart.base.coords),
      (spatialB (w.patches n).chart y-d • (1:Mat)).det=0) :
    discr (c.targetMetric-d • c.sourceMetric)=0 := by
  let z := w.normalZoom rpos hs ht
  have sa (n) : z.source.sectionAt n=s n := w.source.section_eq (fun _ => rfl) n
  have sb (n) : z.target.sectionAt n=t n := w.target.section_eq (fun j => (w.scales j).symm) n
  let x := c.base
  have hx : x∈c.patch := Metric.mem_ball_self rpos
  let A := Real.exp (2*x 0)
  let u := dot w.source.velocity w.source.velocity
  let v := dot w.target.velocity w.target.velocity
  have ls := ruler_geometry_limits z.source z.source_bounds z.source_plane z.small hx
  have lt := ruler_geometry_limits z.target z.target_bounds z.target_plane z.small hx
  have lu := ruler_speed_limit z.source z.small hx
  have lv := ruler_speed_limit z.target z.small hx
  simp only [sa] at ls lu; simp only [sb] at lt lv
  have ks : Tendsto (fun n => (s n).metric x) atTop (𝓝 (A • c.sourceMetric)) := w.source_metric.symm ▸ ls.2
  have kt : Tendsto (fun n => (t n).metric x) atTop (𝓝 (A • c.targetMetric)) := w.target_metric.symm ▸ lt.2
  have data := (ks.prodMk_nhds (lu.prodMk_nhds ls.1)).prodMk_nhds (kt.prodMk_nhds (lv.prodMk_nhds lt.1))
  have lim := (pencil_continuous d).continuousAt.tendsto.comp data
  let f := fun n => orbitPencilDet d (((s n).metric x,(s n).speed x,(s n).connection x),
    ((t n).metric x,(t n).speed x,(t n).connection x))
  have eq (n) : f n=0 := by
    let p := w.patches n
    let m := p.placement (w.positive n).ne' (w.scales n)
    have src := w.source.positions.regular n x hx
    have tgt := w.target.positions.regular n x hx
    have spec' := p.spectrum_of_germ d (spec n) hx
    have mem := p.target_sub (p.target_section x hx)
    simp only [physicalPoint,w.scales] at mem spec'
    have sp : (spatialB m.chart ((t n).position x)-d • (1:Mat)).det=0 := by
      change (spatialB (zoomChart p.chart _ _ (s n).scale (w.positive n).ne') _-_).det=0
      rw [zoomChart_spatial _ _ _ (w.positive n).ne' mem]; exact spec'
    obtain ⟨ε,pos,fl⟩ := hs.speed
    obtain ⟨η,pp,ff⟩ := ht.speed
    have det := placement_eigenvalue isOpen_ball m hx (src.of_le (by decide)) (tgt.differentiableAt (by norm_num))
      (abs_pos.mp (pos.trans_le (fl n x hx))) (abs_pos.mp (pp.trans_le (ff n x hx))) d sp
    rw [relative_determinant] at det; exact det
  change Tendsto f atTop (𝓝 (orbitPencilDet d ((A • c.sourceMetric,u,0),(A • c.targetMetric,v,0)))) at lim
  rw [limiting_pencil] at lim
  have zero := tendsto_nhds_unique lim (tendsto_const_nhds.congr (fun n => (eq n).symm))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right different)).resolve_left (pow_ne_zero 2 (Real.exp_pos _).ne')

theorem transverse_factorization (K N : Sym) {lo hi : ℝ} (ne : lo≠hi)
    (left : discr (N-lo • K)=0) (right : discr (N-hi • K)=0) (d : ℝ) :
    discr (N-d • K)=discr K*((lo-d)*(hi-d)) := by
  let b := N 0*K 2+N 2*K 0-2*N 1*K 1
  have e (t : ℝ) : discr (N-t • K)=discr N-t*b+t^2*discr K := by simp [discr,b]; ring
  rw [e] at left right ⊢
  have ab : (hi-lo)*(b-(hi+lo)*discr K)=0 := by linear_combination left-right
  have coeff := sub_eq_zero.mp ((mul_eq_zero.mp ab).resolve_left (sub_ne_zero.mpr ne.symm))
  rw [coeff] at left ⊢; linear_combination left

private theorem plane_discr (a M L : ℝ) : discr (planeMetric a M L)=a^2*M^2 := by
  simp [discr,planeMetric]; ring

private theorem plane_symbol (a M L μ v : ℝ) (pa : a≠0) (pm : M≠0) :
    fluxSymbol μ v (planeMetric a M L)=(μ*v/(a*M^2)) • ![M^2,-(L*M),1+L^2] := by
  unfold fluxSymbol inverseForm; rw [plane_discr]
  funext i; fin_cases i <;> simp [planeMetric] <;> field_simp <;> ring

theorem plane_symbol_independent {a b M L : ℝ} (pa : a≠0) (pb : b≠0) (pm : M≠0)
    (nf : L≠0 ∨ M^2≠1) :
    independent (a • (![1,0,1]:Sym)) (b • ![M^2,-(L*M),1+L^2]) := by
  intro eq
  have e := congrFun eq 0
  have h := congrFun eq 1
  simp [normal,symbol,crossProduct] at e h
  have l : L=0 := ((e.resolve_left pa).resolve_left pb).resolve_right pm
  have m : M^2=1 := by
    subst L
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (a*b)*(M^2-1)=0 by linear_combination h)).resolve_left (mul_ne_zero pa pb)
  exact nf.elim (fun n => n l) (fun n => n m)

/-- The fixed shape conditions used in phase compactness follow from
the two other actual eigenvalues, a principal limiting orbit and the
nonaffine angular/shear data. The axial value may initially have any rank. -/
theorem MatchedDevelopment.shape_of_spectrum {c s t} (w : MatchedDevelopment c s t)
    (rpos : 0<c.radius) (src : 0<dot w.source.velocity w.source.velocity)
    (tgt : 0<c.targetSpeedSq) (principal : c.targetSpeedSq=c.axial*dot w.source.velocity w.source.velocity)
    (ord : c.lo<c.hi) (lo : c.lo≠c.axial) (hi : c.hi≠c.axial)
    (ang : c.angular≠0) (nf : c.shear≠0 ∨ c.angular^2≠1)
    (spectrum : ∀ n, ∀ᶠ y in 𝓝 (placed (w.patches n).chart (w.patches n).chart.base.coords),
      (spatialB (w.patches n).chart y-c.lo • (1:Mat)).det=0 ∧
      (spatialB (w.patches n).chart y-c.hi • (1:Mat)).det=0) : c.ShapeRegular := by
  obtain ⟨N,hs,ht⟩ := w.common_margins src (w.target_sq ▸ tgt) ang
  have dif (d) (neq : d≠c.axial) : dot w.target.velocity w.target.velocity-d*dot w.source.velocity w.source.velocity≠0 := by
    rw [← w.target_sq,principal,← sub_mul]; exact mul_ne_zero (sub_ne_zero.mpr neq.symm) src.ne'
  let tt := w.tail N
  have left := tt.transverse_root rpos hs ht c.lo (dif _ lo) (fun n => (spectrum (n+N)).mono (fun _ h => h.1))
  have right := tt.transverse_root rpos hs ht c.hi (dif _ hi) (fun n => (spectrum (n+N)).mono (fun _ h => h.2))
  have roots := transverse_factorization _ _ ord.ne left right
  have det : 0<discr c.sourceMetric := by rw [w.source_metric,plane_discr]; simpa using sq_pos_of_pos w.source.positive
  let μ := Real.sqrt (dot w.source.velocity w.source.velocity*discr c.sourceMetric)
  have mu : 0<μ := Real.sqrt_pos.mpr (mul_pos src det)
  let a := μ*c.targetSpeedSq/w.source.factor
  let b := μ*dot w.source.velocity w.source.velocity/(w.target.factor*c.angular^2)
  have pa : 0<a := div_pos (mul_pos mu tgt) w.source.positive
  have pb : 0<b := div_pos (mul_pos mu src) (mul_pos w.target.positive (sq_pos_of_ne_zero ang))
  have fst : c.sourceSymbol=a • (![1,0,1]:Sym) := by
    rw [w.symbol₀]; change fluxSymbol μ _ c.sourceMetric=_
    rw [w.source_metric,plane_symbol _ _ _ _ _ w.source.positive.ne' one_ne_zero]; norm_num [a]
  have snd : c.targetSymbol=b • ![c.angular^2,-(c.shear*c.angular),1+c.shear^2] := by
    rw [w.symbol₁]; change fluxSymbol μ _ c.targetMetric=_
    rw [w.target_metric,plane_symbol _ _ _ _ _ w.target.positive.ne' ang]
  refine ⟨rpos,?_,?_,?_,?_,tgt,det,ord.le,roots,ang,nf⟩
  · rw [fst]; simpa using pa
  · rw [fst,discr_scale]; simpa [discr] using (sq_pos_of_pos pa)
  · rw [fst,snd]; exact plane_symbol_independent pa.ne' pb.ne' ang nf
  · rw [Cylinder.pencil,roots]; exact mul_ne_zero det.ne' (mul_ne_zero (sub_ne_zero.mpr lo) (sub_ne_zero.mpr hi))

/-- H.1 from three distinct physical spectral germs and the based
principal log-polar development. Strict interlacing is a conclusion. -/
theorem phase_of_simple_spectrum (c : Cylinder) (s t : ℕ → OrbitSection) (w : MatchedDevelopment c s t)
    (rpos : 0<c.radius) (src : 0<dot w.source.velocity w.source.velocity) (tgt : 0<c.targetSpeedSq)
    (principal : c.targetSpeedSq=c.axial*dot w.source.velocity w.source.velocity)
    (ord : c.lo<c.hi) (lo : c.lo≠c.axial) (hi : c.hi≠c.axial)
    (ang : c.angular≠0) (nf : c.shear≠0 ∨ c.angular^2≠1)
    (spectrum : ∀ n, ∀ᶠ y in 𝓝 (placed (w.patches n).chart (w.patches n).chart.base.coords),
      (spatialB (w.patches n).chart y-c.lo • (1:Mat)).det=0 ∧ (spatialB (w.patches n).chart y-c.hi • (1:Mat)).det=0)
    (plus minus : ℝ)
    (sp : ∀ n, forceSlope (placed (w.patches n).chart) (s n).generator (w.patches n).chart.base.coords=plus)
    (tp : ∀ n, forceSlope (inverseCoord (w.patches n).chart) (t n).generator
      (placed (w.patches n).chart (w.patches n).chart.base.coords)=minus) :
    let q := fun n => sectionZoom (s n) (t n)
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch :=
  phase_on_common_box c s t (w.shape_of_spectrum rpos src tgt principal ord lo hi ang nf spectrum) w src plus minus sp tp

end
end Ericksen.Phase
