import Ericksen.LocalSectionPressure

namespace Ericksen.Phase
open Filter Set Topology Matrix Ericksen.Local Ericksen.Frame
noncomputable section

/-- Every two-dimensional field in this zoom is measured from the same
two Euclidean sections used to test the actual placement. -/
def sectionZoom (s t : OrbitSection) : Zoom where
  b x := t.connection x-s.connection x
  K := s.metric
  N := t.metric
  U := s.speed
  V := t.speed
  δ := s.scale
  a x := fluxSymbol (s.density x) (t.speed x) (s.metric x)
  c x := fluxSymbol (s.density x) (s.speed x) (t.metric x)

structure SectionDevelopment (c : Cylinder) (s : ℕ → OrbitSection) (M L : ℝ) where
  plane : P →L[ℝ] V
  velocity : V
  rotation : V →L[ℝ] V
  factor : ℝ
  positive : 0<factor
  inner : ∀ u v, dot (plane u) (plane v)=factor*(u 0*v 0+u 1*v 1)
  normal : ∀ u, dot velocity (plane u)=0
  based : ∀ n, (s n).position c.base=0
  base_limit : Tendsto (fun n => (s n).generator.field (s n).origin) atTop (𝓝 velocity)
  spin_limit : Tendsto (fun n => (s n).generator.rotation) atTop (𝓝 rotation)
  displacement_limit : ∀ x∈c.patch, Tendsto (fun n => (s n).position x) atTop
    (𝓝 (plane (planar M L x-planar M L c.base)))
  positions : UniformJets 5 c.patch (fun n => (s n).position)

def SectionDevelopment.ruler {c s M L} (w : SectionDevelopment c s M L) (q : ℕ → Zoom) (sc : ∀ n, (q n).δ=(s n).scale) :
    BasedRuler c q (fun n => (s n).speed) M L where
  gen n := (s n).generator
  origin n := (s n).origin
  displacement n := (s n).position
  plane := w.plane
  velocity := w.velocity
  rotation := w.rotation
  based := w.based
  realize n _ _ := by rw [sc n]; rfl
  base_limit := w.base_limit
  spin_limit := w.spin_limit
  displacement_limit := w.displacement_limit

theorem SectionDevelopment.section_eq {c s M L} (w : SectionDevelopment c s M L) {q} (sc : ∀ n, (q n).δ=(s n).scale) (n) :
    ((w.ruler q sc).sectionAt n)=s n := by
  simp only [BasedRuler.sectionAt,SectionDevelopment.ruler,sc]

structure SectionMargins (S : Set P) (s : ℕ → OrbitSection) : Prop where
  speed : Separated S (fun n => (s n).speed)
  metric : Separated S (fun n x => discr ((s n).metric x))

/-- The tangent constants and geometric developments of the two actual
sections. The two pressures are read solely at each original chart base. -/
structure MatchedDevelopment (c : Cylinder) (s t : ℕ → OrbitSection) where
  source : SectionDevelopment c s 1 0
  target : SectionDevelopment c t c.angular c.shear
  scales : ∀ n, (t n).scale=(s n).scale
  small : Tendsto (fun n => (s n).scale) atTop (𝓝 0)
  positive : ∀ n, 0<(s n).scale
  patches : ∀ n, DevelopedPatch c.patch (s n) (t n) c.axial
  orient : ∀ᶠ n in atTop, 0<(s n).density c.base
  source_coeff : c.axial • gradientCoeffs source.velocity source.rotation source.plane = ![c.sourceCos,c.sourceSin]
  target_coeff : gradientCoeffs target.velocity target.rotation target.plane = ![c.targetCos,c.targetSin]
  axial_ne : c.axial≠0
  variation : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε≤max
    ‖gradientCoeffs ((s n).generator.field (s n).origin) (s n).generator.rotation source.plane‖
    ‖gradientCoeffs ((t n).generator.field (t n).origin) (t n).generator.rotation target.plane‖
  source_metric : c.sourceMetric=planeMetric source.factor 1 0
  target_metric : c.targetMetric=planeMetric target.factor c.angular c.shear
  target_sq : c.targetSpeedSq=dot target.velocity target.velocity
  symbol₀ : c.sourceSymbol=fluxSymbol (Real.sqrt (dot source.velocity source.velocity*discr c.sourceMetric))
    c.targetSpeedSq c.sourceMetric
  symbol₁ : c.targetSymbol=fluxSymbol (Real.sqrt (dot source.velocity source.velocity*discr c.sourceMetric))
    (dot source.velocity source.velocity) c.targetMetric

private lemma sign_on_ball (c : Cylinder) (pos : 0<c.radius) (f : P → ℝ) (ct : ContinuousOn f c.patch)
    (nz : ∀ x∈c.patch, f x≠0) (ori : 0<f c.base) {x : P} (hx : x∈c.patch) : 0<f x := by
  by_contra! neg
  obtain ⟨y,hy,e⟩ := ((convex_ball c.base c.radius).isPreconnected.intermediate_value hx (Metric.mem_ball_self pos) ct)
    (show (0:ℝ)∈Icc (f x) (f c.base) from ⟨neg,ori.le⟩)
  exact nz y hy e

private theorem margin_ne {S} {f : ℕ → P → ℝ} (a : Separated S f) (n) {x} (hx : x∈S) : f n x≠0 := by
  obtain ⟨ε,h,m⟩ := a; exact abs_pos.mp (h.trans_le (m n x hx))

private def relabel {S s t s' t'} (m : OrbitPlacement S s t) (a : s'=s) (b : t'=t) : OrbitPlacement S s' t' := by
  subst s'; subst t'; exact m

private lemma relabel_chart {S s t s' t'} (m : OrbitPlacement S s t) (a : s'=s) (b : t'=t) :
    (relabel m a b).chart=m.chart := by subst s'; subst t'; rfl

private theorem relabel_pressure {S s t s' t'} (m : OrbitPlacement S s t) (a : s'=s) (b : t'=t) (k l : ℝ) :
    (HasLocalSectionPressure m.forward k ∧ HasLocalSectionPressure m.backward l) →
      HasLocalSectionPressure (relabel m a b).forward k ∧ HasLocalSectionPressure (relabel m a b).backward l := by
  subst s'; subst t'; exact id

def MatchedDevelopment.normalZoom {c s t} (w : MatchedDevelopment c s t) (rpos : 0<c.radius)
    (hs : SectionMargins c.patch s) (ht : SectionMargins c.patch t) :
    NormalZoom c (fun n => sectionZoom (s n) (t n)) := by
  let q := fun n => sectionZoom (s n) (t n)
  let a := w.source.ruler q (fun _ => rfl)
  let b := w.target.ruler q (fun n => (w.scales n).symm)
  have sa (n) : a.sectionAt n=s n := w.source.section_eq _ n
  have sb (n) : b.sectionAt n=t n := w.target.section_eq _ n
  have ba : a.SectionBounds := ⟨w.source.positions,by simpa only [sa] using hs.speed,by simpa only [sa] using hs.metric⟩
  have bb : b.SectionBounds := ⟨w.target.positions,by simpa only [sb] using ht.speed,by simpa only [sb] using ht.metric⟩
  let m (n) : OrbitPlacement c.patch (s n) (t n) := (w.patches n).placement (w.positive n).ne' (w.scales n)
  let m' (n) : OrbitPlacement c.patch (a.sectionAt n) (b.sectionAt n) :=
    relabel (m n) (sa n) (sb n)
  have chart (n) : (m' n).chart=(m n).chart := relabel_chart _ _ _
  refine ⟨w.small,w.positive,a,b,ba,bb,⟨w.source.factor,w.source.positive,w.source.inner,w.source.normal⟩,
    ⟨w.target.factor,w.target.positive,w.target.inner,w.target.normal⟩,m',?_,?_,w.source_coeff,w.target_coeff,
    w.axial_ne,w.variation,w.source_metric,w.target_metric,w.target_sq,w.symbol₀,w.symbol₁,?_,?_,?_,?_,?_⟩
  · intro x hx
    have quant := section_quantities a ba w.small
    filter_upwards [w.orient] with n hn
    rw [sa n]
    apply le_of_lt (sign_on_ball c rpos _ _ _ hn hx)
    · intro y hy; have ct := (quant.density.regular n y hy).continuousAt
      rw [sa n] at ct; exact ct.continuousWithinAt
    · intro y hy h; have sq := density_square (s n) y (margin_ne hs.speed n hy)
      rw [h,zero_pow (by decide : 2≠0)] at sq; exact mul_ne_zero (margin_ne hs.speed n hy) (margin_ne hs.metric n hy) sq.symm
  · intro x hx; apply Eventually.of_forall; intro n
    rw [chart n,sb n]
    have tgt := (w.patches n).target_sub ((w.patches n).target_section x hx)
    unfold physicalPoint at tgt
    rw [w.scales n] at tgt
    change (spatialB (zoomChart (w.patches n).chart (s n).origin (t n).origin (s n).scale (w.positive n).ne') ((t n).position x)-c.axial • (1:Mat)).det=0
    rw [zoomChart_spatial _ _ _ (w.positive n).ne' tgt]
    simpa only [physicalPoint,w.scales n] using (w.patches n).section_spectrum hx
  all_goals intros; simp only [sa,sb]; rfl

/-- H.1 on the specified ball when the actual horizontal Gram
denominators are separated there. The fixed slopes are base readings. -/
theorem phase_of_developed_patches (c : Cylinder) (s t : ℕ → OrbitSection) (shape : c.ShapeRegular)
    (w : MatchedDevelopment c s t) (hs : SectionMargins c.patch s) (ht : SectionMargins c.patch t)
    (plus minus : ℝ)
    (sp : ∀ n, forceSlope (placed (w.patches n).chart) (s n).generator (w.patches n).chart.base.coords=plus)
    (tp : ∀ n, forceSlope (inverseCoord (w.patches n).chart) (t n).generator
      (placed (w.patches n).chart (w.patches n).chart.base.coords)=minus) :
    let q := fun n => sectionZoom (s n) (t n)
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  let z := w.normalZoom shape.radius_pos hs ht
  have both (n) : HasLocalSectionPressure (z.placement n).forward ((s n).scale*plus) ∧
      HasLocalSectionPressure (z.placement n).backward ((s n).scale*minus) := by
    have p := (w.patches n).local_pressures Metric.isOpen_ball (w.positive n).ne' (w.scales n)
      (fun x hx => (w.source.positions.regular n x hx).continuousAt) (fun x hx => (w.target.positions.regular n x hx).continuousAt)
    rw [sp n,tp n,w.scales n] at p
    apply relabel_pressure _ _ _ _ _ p
    · exact w.source.section_eq (fun _ => rfl) n
    · exact w.target.section_eq (fun j => (w.scales j).symm) n
  exact phase_of_local_pressures _ _ shape z plus minus (fun n => (both n).1) (fun n => (both n).2)

end
end Ericksen.Phase
