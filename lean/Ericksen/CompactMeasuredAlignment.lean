import Ericksen.FixedSpectrumAlignmentReduction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior MvPolynomial

/-- A convergent bounded sequence of physical state readings at one fixed positive
simple spectrum has a genuine physical limit with those exact seventeen readings.
The limiting frame and its two equilibrium pressures are reconstructed. -/
theorem measured_state_limit {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : ℕ → BasedFrame d) {M : ℝ} (hm : 0≤M) (b : ∀ n,‖brackets (g n).state‖≤M)
    {s : Vec 17} (lim : Tendsto (fun n=>(g n).state) atTop (𝓝 s)) :
    ∃ h : BasedFrame d,h.state=s ∧ AnalyticOnNhd ℝ (placed h.chart) h.chart.source := by
  have finite (n):=(g n).unit_reading_germ pos inj (b n)
  obtain ⟨a,_,φ,mono,cv⟩:=(compact_boundedBasedData d (isolated_both_rulers pos inj).1 hm).tendsto_subseq (fun n=>(finite n).1)
  let S:=fun n=>radiusRulers (g (φ n)) 1
  have germs (n) : ∀ᶠ x in 𝓝 (0:V),spatialLaw (cartesianRate d) (S n) x:=(finite (φ n)).2
  have val (n) : (S n 0).1=(g (φ n)).state:=by
    rw [show (S n 0).1=dilation 1 (g (φ n)).state from (radius_ruler_mark _ zero_lt_one pos inj).1]
    ext i;simp [dilation]
  have ss : a.1=s:=tendsto_nhds_unique ((continuous_fst.continuousAt.tendsto.comp cv).congr val) (lim.comp mono.tendsto_atTop)
  obtain ⟨r,pr,T,init,an,law,_,pass⟩:=analytic_ruler_germ_of_limit d S cv germs
  have fits:=radius_constraints_at_limit pos inj (fun n=>g (φ n)) (fun _=>zero_lt_one) pass
  have press (n):=radius_ruler_pressures (g (φ n)) zero_lt_one pos inj
  have origin : (0:V)∈ball 0 r:=mem_ball_self pr
  obtain ⟨p,pp⟩:=pressure_at_ruler_limit germs an law pass (fun i j=>(strain_entries_analytic d i j).1)
    (fun n=>let ⟨p,_,h,_⟩:=press n;⟨p,h⟩) origin
  obtain ⟨q,qq⟩:=pressure_at_ruler_limit germs an law pass (B:=fun X=>(stateStrain d X).adjugate)
    (fun i j=>(strain_entries_analytic d i j).2) (fun n=>let ⟨_,q,_,h⟩:=press n;⟨q,h⟩) origin
  obtain ⟨h,_,_,_,_,state,analytic⟩:=chart_of_rotation_rulers pos pr an law fits ⟨p,q,pp,qq⟩
  exact ⟨h,state.trans ((congrArg Prod.fst init).trans ss),analytic⟩

/-- The normalized incidence restricted to measured physical states is itself compact.
The proof closes the physical subset by reconstructing analytic limits, without a
claim that every real algebraic point is a physical state. -/
theorem compact_measured_incidence {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) :
    IsCompact {z : Vec 17 × Vec 4 | z∈stateKernelSet d ∧ ∃ f : BasedFrame d,f.state=z.1} := by
  have comp:=compact_state_kernel d (isolated_both_rulers pos inj).1
  apply comp.of_isClosed_subset _ (fun _ h=>h.1)
  apply IsSeqClosed.isClosed
  intro Z z mem lim
  have incl (n) : Z n∈stateKernelSet d:=(mem n).1
  obtain ⟨f,rep⟩:=Classical.axiomOfChoice (fun n=>(mem n).2)
  obtain ⟨h,hs,_⟩:=measured_state_limit pos inj f zero_le_one
    (fun n=>by rw [rep n];exact norm_le_of_squareSum_one (incl n).2.1)
    ((continuous_fst.continuousAt.tendsto.comp lim).congr (fun n=>(rep n).symm))
  exact ⟨comp.isClosed.mem_of_tendsto lim (Eventually.of_forall incl),h,hs⟩

/-- Qualitative uniform separation on all normalized physical states. Away from a
specified neighborhood of the principal lines the derivative polynomial has a
positive lower bound depending only on the spectrum and the requested separation. -/
theorem measured_incidence_separation {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {ε : ℝ} (pe : 0<ε) : ∃ δ>0,∀ (s : Vec 17) (v : V) (k : ℝ),
      (s,Fin.snoc v k)∈stateKernelSet d → (∃ f : BasedFrame d,f.state=s) →
      ε≤eval (Sum.elim s (Fin.snoc v k)) alignmentAnglePoly →
      δ≤eval (Sum.elim s (Fin.snoc v k)) (alignmentDerivativePoly d) := by
  let read (p : MvPolynomial (Fin 17 ⊕ Fin 4) ℝ) (z : Vec 17 × Vec 4):=eval (Sum.elim z.1 z.2) p
  have ct (p) : Continuous (read p):=p.continuous_eval.comp (continuous_pi fun i=>by
    cases i with
    | inl i=>exact (continuous_apply i).comp continuous_fst
    | inr i=>exact (continuous_apply i).comp continuous_snd)
  let K:={z : Vec 17 × Vec 4 | z∈stateKernelSet d ∧ ∃ f : BasedFrame d,f.state=z.1}
  let L:=K∩{z | ε≤read alignmentAnglePoly z}
  have comp : IsCompact L:=(compact_measured_incidence pos inj).inter_right (isClosed_le continuous_const (ct _))
  by_cases ne : L.Nonempty
  · obtain ⟨z,hz,minimal⟩:=comp.exists_isMinOn ne (ct (alignmentDerivativePoly d)).continuousOn
    let v:=fun i : Fin 3=>z.2 i.castSucc
    let k:=z.2 (Fin.last 3)
    have sn : Fin.snoc v k=z.2:=Fin.snoc_init_self z.2
    obtain ⟨⟨ker,f,rep⟩,ang⟩:=hz
    have inc : (z.1,Fin.snoc v k)∈stateKernelSet d:=sn.symm ▸ ker
    have nonzero : read (alignmentDerivativePoly d) z≠0:=by
      intro zero
      have bad:=represented_alignment_polynomial_zero pos inj inc f rep (by rw [sn];exact zero)
      rw [sn] at bad
      exact pe.not_le (ang.trans_eq bad)
    have positive : 0<read (alignmentDerivativePoly d) z:=by
      apply lt_of_le_of_ne _ (Ne.symm nonzero)
      have ev:=(alignment_polynomial_evaluation d z.1 v k).2
      rw [sn] at ev
      change 0≤eval _ _
      rw [ev];unfold rulerSkewSquare;positivity
    refine ⟨_,positive,?_⟩
    intro s v k inc rep sep
    exact (isMinOn_iff.mp minimal) (s,Fin.snoc v k) (show (s,Fin.snoc v k)∈L from ⟨⟨inc,rep⟩,sep⟩)
  · refine ⟨1,zero_lt_one,?_⟩
    intro s v k inc rep sep
    exact False.elim (ne ⟨(s,Fin.snoc v k),⟨inc,rep⟩,sep⟩)

/-- Unconditional qualitative form of Lemma I.2. At fixed spectrum a sufficiently
small derivative sum relative to bracket times speed forces arbitrarily small
angle sine at every actual mark. No power or rate of decay is assumed. -/
theorem physical_uniform_alignment {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {ε : ℝ} (pe : 0<ε) : ∃ δ>0,∀ (f : BasedFrame d) (k : ℝ) (Y D : Generator k),
      (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) →
      0<readingLength (brackets f.state) → 0<readingLength (Y.field f.chart.base.coords) →
      similarityHS Y+similarityHS D<δ*(readingLength (brackets f.state)*readingLength (Y.field f.chart.base.coords)) →
      ∃ i : Fin 3,directorSine f (Y.field f.chart.base.coords) i<ε := by
  obtain ⟨b,pb,gap⟩:=measured_incidence_separation pos inj (pow_pos pe 6)
  let δ:=min 1 (min b 1)
  have pd : 0<δ:=lt_min zero_lt_one (lt_min pb zero_lt_one)
  refine ⟨δ,pd,?_⟩
  intro f k Y D law B L small
  obtain ⟨h,P,Q,matchLaw,hb,hu,_,angles,hy,hd⟩:=normalize_alignment_mark f Y D law B L
  have d1 : δ≤1:=min_le_left .. 
  have db : δ≤b:=(min_le_right ..).trans (min_le_left ..)
  have p : 0<readingLength (brackets f.state)*readingLength (Y.field f.chart.base.coords):=mul_pos B L
  have norm : similarityHS P+similarityHS Q<δ:=by
    rw [hy,hd,←mul_add,←div_eq_inv_mul]
    exact (div_lt_iff₀ p).mpr small
  have p0 : 0≤similarityHS P:=Real.sqrt_nonneg _
  have q0 : 0≤similarityHS Q:=Real.sqrt_nonneg _
  have rate:=((similarityHS_ge_rate P).trans (le_add_of_nonneg_right q0)).trans ((norm.le).trans d1)
  obtain ⟨v,inc,ap,ep⟩:=measured_alignment_polynomials h pos inj P Q matchLaw hb hu rate
  by_contra! none
  have low : ε^6≤∏ i,directorSine h (P.field h.chart.base.coords) i^2:=by
    have hprod:=Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin 3=>ε^2) (g:=fun i=>directorSine h (P.field h.chart.base.coords) i^2)
      (fun _ _=>sq_nonneg _) (fun i _=>pow_le_pow_left₀ pe.le ((none i).trans_eq (angles i).symm) 2)
    simpa [←pow_mul] using hprod
  have bad:=gap _ _ _ inc ⟨h,rfl⟩ (ap.symm ▸ low)
  rw [ep] at bad
  nlinarith [mul_nonneg p0 q0,mul_nonneg (add_nonneg p0 q0) (sub_nonneg.mpr (norm.le.trans d1))]

end
end Ericksen.Plane.Dilation
