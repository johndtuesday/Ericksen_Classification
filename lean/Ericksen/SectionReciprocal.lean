import Ericksen.ReciprocalAmplitude
import Ericksen.PhaseObservations

namespace Ericksen.Phase
noncomputable section
open Set Filter Topology Metric Local Frame
open scoped ContDiff

/-- On the common developed disk the section connections are eventually C²
and its horizontal metric converges to the measured exponential Gram matrix.
Nonzero limiting velocity and angular frequency supply both denominators. -/
theorem SectionDevelopment.connection_and_metric {c s M L} (w : SectionDevelopment c s M L)
    (small : Tendsto (fun n => (s n).scale) atTop (𝓝 0))
    (pv : 0<dot w.velocity w.velocity) (nm : M≠0) :
    (∀ᶠ n in atTop,∀ x∈c.patch,ContDiffAt ℝ 2 (s n).connection x) ∧
    ∀ x∈c.patch,Tendsto (fun n => (s n).metric x) atTop (𝓝 (Real.exp (2*x 0) • planeMetric w.factor M L)) := by
  obtain ⟨u,d,pu,pd,N,b⟩:=(show ∃ u d : ℝ,0<u ∧ 0<d ∧ ∃ N:ℕ,∀ n≥N,∀ x∈c.patch,
      u≤|(s n).speed x| ∧ d≤|discr ((s n).metric x)| from by
    obtain ⟨u,d,pu,pd,h⟩:=w.margin_tail small pv nm
    exact ⟨u,d,pu,pd,eventually_atTop.mp h⟩)
  let v:=w.tail N
  let q n:=sectionZoom (s (n+N)) (s (n+N))
  let r:=v.ruler q (fun _ => rfl)
  have e (n) : r.sectionAt n=s (n+N):=v.section_eq _ n
  have bounds : r.SectionBounds:=⟨v.positions,⟨u,pu,fun n x hx => by simpa only [e] using (b (n+N) (Nat.le_add_left ..) x hx).1⟩,
    ⟨d,pd,fun n x hx => by simpa only [e] using (b (n+N) (Nat.le_add_left ..) x hx).2⟩⟩
  have sδ : Tendsto (fun n => (q n).δ) atTop (𝓝 0):=small.comp (tendsto_add_atTop_nat N)
  constructor
  · apply eventually_atTop.mpr; refine ⟨N,?_⟩
    intro n hn z hz
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
    simpa only [e,Nat.add_comm N k] using
      ((section_quantities r bounds sδ).connection.regular k z hz).of_le (by decide : (2:WithTop ℕ∞)≤4)
  · intro z hz
    have l:=(ruler_geometry_limits r bounds ⟨w.factor,w.positive,w.inner,w.normal⟩ sδ hz).2
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa only [e] using l

end
end Ericksen.Phase

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame
open scoped ContDiff

private abbrev Reading := (V × ℝ) × P × P
private def readVelocity {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading) : V :=
  w.1.1+w.1.2 • t.rotation (m.targetOffset w.2.1)
private def targetColumn {c} (m : MarkedCylinder c) (i : Fin 2) (w : Reading) :=
  fderiv ℝ m.targetOffset w.2.1 (basisVector i)
private def readSpeed {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading) :=
  dot (readVelocity m t w) (readVelocity m t w)
private def readGram {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading) : Sym :=
  let Y:=readVelocity m t w
  let X:=fun i => targetColumn m i w
  let G:=fun i j => dot (X i) (X j)-dot Y (X i)*dot Y (X j)/readSpeed m t w
  ![G 0 0,G 0 1,G 1 1]
private def readReciprocal {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading) :=
  reciprocalSpeedNorm (readSpeed m t w) (readGram m t w) w.2.2

private theorem read_gram_regular {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading)
    (nv : readSpeed m t w≠0) : ContDiffAt ℝ 2 (readSpeed m t) w ∧ ContDiffAt ℝ 2 (readGram m t) w := by
  have dy : ContDiff ℝ ∞ (readVelocity m t) :=
    (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).smul
      (t.rotation.contDiff.comp (m.offsets_smooth.2.comp (contDiff_fst.comp contDiff_snd))))
  have dx (i) : ContDiff ℝ ∞ (targetColumn m i) :=
    (((m.offsets_smooth.2.fderiv_right (m:=∞) (by simp)).comp (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const
  have dots (F G : Reading → V) (f : ContDiff ℝ ∞ F) (g : ContDiff ℝ ∞ G) :
      ContDiffAt ℝ 2 (fun z => dot (F z) (G z)) w := by
    unfold dot; apply ContDiffAt.sum; intro i _
    exact (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3 => ℝ) i).contDiff.comp f).of_le (by decide : (2:WithTop ℕ∞)≤∞)).contDiffAt.mul
      (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3 => ℝ) i).contDiff.comp g).of_le (by decide : (2:WithTop ℕ∞)≤∞)).contDiffAt
  have sp:=dots _ _ dy dy
  have gr (i j : Fin 2):=(dots _ _ (dx i) (dx j)).sub (((dots _ _ dy (dx i)).mul (dots _ _ dy (dx j))).div sp nv)
  refine ⟨sp,contDiffAt_pi.mpr (fun i => ?_)⟩; fin_cases i; exact gr 0 0; exact gr 0 1; exact gr 1 1

private theorem read_reciprocal_regular {c} (m : MarkedCylinder c) (t : Generator 0) (w : Reading)
    (nv : readSpeed m t w≠0) (nd : discr (readGram m t w)≠0)
    (pq : 0<readSpeed m t w*quad (inverseForm (readGram m t w)) w.2.2) :
    ContDiffAt ℝ 2 (readReciprocal m t) w := by
  obtain ⟨sp,n⟩:=read_gram_regular m t w nv
  have ent:=contDiffAt_pi.mp n
  have b (i : Fin 2) : ContDiffAt ℝ 2 (fun z : Reading => z.2.2 i) w :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2 => ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have de:=((ent 0).mul (ent 2)).sub ((ent 1).pow 2)
  have qf:=(((ent 2).div de nd).mul ((b 0).pow 2)).add
    ((((contDiffAt_const (c:=(2:ℝ))).mul ((ent 1).neg.div de nd)).mul (b 0)).mul (b 1))
  have full:=qf.add (((ent 0).div de nd).mul ((b 1).pow 2))
  exact ((sp.mul full).sqrt pq.ne').inv (Real.sqrt_pos.mpr pq).ne'

private theorem read_measured {d box g s t} (q : AnalyticTranslationTangent (d:=d) box g s t)
    {c} (m : MarkedCylinder c) (n : ℕ) (z e : P) :
    let f:=g (q.index n); let t':=targetOrbitSlice q m n
    let w : Reading:=((t.field f.point,f.scale),z,e)
    readSpeed m t w=t'.speed z ∧ readGram m t w=t'.metric z := by
  let V:=targetOrbitSlice q m n
  have vel:=V.velocity_eq z
  dsimp only
  change _=dot (V.velocity z) (V.velocity z) ∧ _=V.metric z
  simp only [OrbitSection.metric,OrbitSection.gramEntry,OrbitSection.mixed,OrbitSection.speed,vel]
  exact ⟨rfl,rfl⟩

/-- The measured normalized reciprocal amplitude converges, with its full
first and second label derivatives, to a positive multiple of exponential
log-radius. The same phase subsequence works on every compact subset of
the inner disk; there is no extra subsequence of metrics or speeds. -/
theorem reciprocal_and_local_regularity {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D₀ : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n))
      (targetOrbitSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D₀.radius/2))) :
    let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
    ∃ k : ℝ,0<k ∧ ∀ K : Set P,IsCompact K → K⊆ball m.label (D₀.radius/2) →
      ScalarC2Converges (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
        (fun z => k*Real.exp (z 0)) K ∧ ∀ z∈K,∀ᶠ n in atTop,
        ContDiffAt ℝ 2 (fun y => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude y) z := by
  let S:=sourceOrbitSlice q m.toMarkedCylinder
  let T:=targetOrbitSlice q m.toMarkedCylinder
  let Z n:=sectionZoom (S n) (T n)
  let b n:=(Z (φ n)).phase m.label
  let par n:V×ℝ:=(t.field (g (q.index n)).point,(g (q.index n)).scale)
  let b₀:V×ℝ:=(q.v,0)
  let U:=dot q.v q.v
  let a:=(m.A*m.R)^2
  let G:=planeMetric a m.M m.K
  have pq (v : V) (nv : v≠0) : 0<dot v v:=lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun h => nv (dotProduct_self_eq_zero.mp h.symm))
  have pu:=pq q.v q.spatial_nonzero
  have pa : 0<a:=sq_pos_of_pos (mul_pos m.positive m.radius)
  have nm : m.M≠0:=by intro h; have v:=m.volume; rw [h,mul_zero,zero_mul] at v; norm_num at v
  have small : Tendsto (fun n => (g (q.index n)).scale) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (high.comp q.increasing.tendsto_atTop)
  have pars : Tendsto par atTop (𝓝 b₀) :=q.spatial_limit.prodMk_nhds small
  let src:=sourceSectionDevelopment m D₀ 0 0 nz
  let dst:=targetSectionDevelopment m D₀ 0 0
  have sv:=src.connection_and_metric small (pq _ q.material_nonzero) one_ne_zero
  have tv:=dst.connection_and_metric small pu nm
  have profiles (x : P) (hx : x∈ball m.label D₀.radius) :
      ContDiffAt ℝ 2 (readReciprocal m.toMarkedCylinder t) (b₀,x,e) ∧
      readReciprocal m.toMarkedCylinder t (b₀,x,e)=reciprocalSpeedNorm U G e *Real.exp (x 0) := by
    let w : Reading:=(b₀,x,e)
    have vel : readSpeed m.toMarkedCylinder t w=U:=by simp [readSpeed,readVelocity,w,b₀,U]
    have nv : readSpeed m.toMarkedCylinder t w≠0:=vel.symm ▸ pu.ne'
    have cv : Tendsto (fun n => (par n,x,e)) atTop (𝓝 w):=pars.prodMk_nhds tendsto_const_nhds
    have gram:=((read_gram_regular _ _ w nv).2.continuousAt.tendsto.comp cv).congr
      (fun n => (read_measured q m.toMarkedCylinder n x e).2)
    have eq : readGram m.toMarkedCylinder t w=Real.exp (2*x 0) • G := tendsto_nhds_unique gram (tv.2 x hx)
    have scale : Real.exp (2*x 0) • G=planeMetric (Real.exp (2*x 0)*a) m.M m.K:=by unfold G planeMetric; rw [smul_smul]
    have pscale:=mul_pos (Real.exp_pos (2*x 0)) pa
    have nd : discr (readGram m.toMarkedCylinder t w)≠0 := by
      rw [eq,scale]; have de : ∀ h,discr (planeMetric h m.M m.K)=h^2*m.M^2 := by intro h; simp [discr,planeMetric]; ring
      rw [de]; exact mul_ne_zero (pow_ne_zero 2 pscale.ne') (pow_ne_zero 2 nm)
    have ps : 0<readSpeed m.toMarkedCylinder t w * quad (inverseForm (readGram m.toMarkedCylinder t w)) e := by
      rw [vel,eq,scale]; exact mul_pos pu (plane_dual_positive pscale nm _ ne)
    refine ⟨read_reciprocal_regular _ _ w nv nd ps,?_⟩
    change reciprocalSpeedNorm (readSpeed _ t w) (readGram _ t w) e=_
    rw [vel,eq]; exact (reciprocal_log_profile U a m.M m.K pu pa nm e ne _).1
  refine ⟨reciprocalSpeedNorm U G e,(reciprocal_log_profile U a m.M m.K pu pa nm e ne 0).2,?_⟩
  intro K compact sub
  have incl : K⊆ball m.label D₀.radius:=sub.trans (ball_subset_ball (half_le_self D₀.positive.le))
  have C : C2Converges b (fun _ => e) K:=⟨phase.value.mono sub,phase.first.mono sub,phase.second.mono sub⟩
  have reg : ∀ᶠ n in atTop,∀ z∈K,ContDiffAt ℝ 2 (b n) z:=by
    filter_upwards [mono.tendsto_atTop.eventually (sv.1.and tv.1)] with n h z hz
    exact contDiffAt_const.smul ((h.2 _ (incl hz)).sub (h.1 _ (incl hz)))
  have r:=scalar_observation_C2 compact (par ∘ φ) (pars.comp mono.tendsto_atTop) b C reg
    (readReciprocal m.toMarkedCylinder t) (fun z hz => (profiles z (incl hz)).1)
  have maps : (fun n z => readReciprocal m.toMarkedCylinder t ((par ∘ φ) n,z,b n z))=
      (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z) := by
    funext n z
    obtain ⟨vel,gram⟩:=read_measured q m.toMarkedCylinder (φ n) z (b n z)
    change reciprocalSpeedNorm (readSpeed _ t (par (φ n),z,b n z)) (readGram _ t (par (φ n),z,b n z)) (b n z)=_
    rw [show readSpeed _ t (par (φ n),z,b n z)=_ from vel,show readGram _ t (par (φ n),z,b n z)=_ from gram]
    apply normalized_reciprocal (Z (φ n)) m.label z
    exact add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (nz _))))
  rw [maps] at r
  have eq {x : P} (hx : x∈K) : (fun z => readReciprocal m.toMarkedCylinder t (b₀,z,e)) =ᶠ[𝓝 x]
      (fun z => reciprocalSpeedNorm U G e*Real.exp (z 0)) :=
    mem_of_superset (isOpen_ball.mem_nhds (incl hx)) fun z hz => (profiles z hz).2
  constructor
  · exact ⟨r.value.congr_right (fun _ hx => (eq hx).self_of_nhds),
      r.first.congr_right (fun _ hx => (eq hx).fderiv_eq),
      r.second.congr_right (fun _ hx => ((eq hx).fderiv (𝕜:=ℝ)).fderiv_eq)⟩
  · intro z hz
    have cv : Tendsto (fun n => ((par ∘ φ) n,z,b n z)) atTop (𝓝 (b₀,z,e)) :=
      (pars.comp mono.tendsto_atTop).prodMk_nhds (tendsto_const_nhds.prodMk_nhds (C.value.tendsto_at hz))
    have loc:=cv.eventually ((profiles z (incl hz)).1.eventually (by norm_num))
    filter_upwards [reg,loc] with n rn fn
    rw [←congrFun maps n]
    have graph : ContDiffAt ℝ 2 (fun y : P => ((par ∘ φ) n,y,b n y)) z :=
      contDiffAt_const.prodMk (contDiffAt_id.prodMk (rn z hz))
    have comp:=fn.comp z graph
    exact comp

/-- On the same physical phase subsequence the normalized reciprocal and
its first two derivatives converge on compact subsets of the inner disk. -/
theorem reciprocal_on_phase_subsequence {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D₀ : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n))
      (targetOrbitSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D₀.radius/2))) :
    let Z:=fun n => sectionZoom (sourceOrbitSlice q m.toMarkedCylinder n) (targetOrbitSlice q m.toMarkedCylinder n)
    ∃ k : ℝ,0<k ∧ ∀ K : Set P,IsCompact K → K⊆ball m.label (D₀.radius/2) →
      ScalarC2Converges (fun n z => (Z (φ n)).m m.label*(Z (φ n)).reciprocalAmplitude z)
        (fun z => k*Real.exp (z 0)) K := by
  obtain ⟨k,pk,h⟩:=reciprocal_and_local_regularity m D₀ nz high φ mono e ne phase
  exact ⟨k,pk,fun K hc hs => (h K hc hs).1⟩

end
end Ericksen.Plane
