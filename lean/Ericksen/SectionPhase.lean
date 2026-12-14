import Ericksen.SymbolLimits

namespace Ericksen.Phase
open Set Filter Topology Metric Matrix Ericksen.Local
noncomputable section

/-- On the chosen oriented chart the first symbol is μ V K⁻¹ and the second
is μ U N⁻¹. The two scalar slopes use the paper's sign convention. -/
structure SectionGeometry {c q} (d : DevelopedReadings c q) where
  source : d.source.SectionBounds
  target : d.target.SectionBounds
  phase : ∀ n x, x∈c.patch → (q n).b x=(d.target.sectionAt n).connection x-(d.source.sectionAt n).connection x
  first : ∀ n x, x∈c.patch → (q n).a x=fluxSymbol ((d.source.sectionAt n).density x)
    ((d.target.sectionAt n).speed x) ((d.source.sectionAt n).metric x)
  second : ∀ n x, x∈c.patch → (q n).c x=fluxSymbol ((d.source.sectionAt n).density x)
    ((d.source.sectionAt n).speed x) ((d.target.sectionAt n).metric x)
  plus : ℝ
  minus : ℝ

structure SectionBalance {c q} (d : DevelopedReadings c q) extends SectionGeometry d where
  forward : ∀ n x, x∈c.patch → fluxDiv (q n).a (q n).b x=(q n).δ*((d.source.sectionAt n).density x*plus)
  reverse : ∀ n x, x∈c.patch → fluxDiv (q n).c (q n).b x=(q n).δ*(-((d.source.sectionAt n).density x*minus))

def SectionBalance.normalizedSource {c q} {d : DevelopedReadings c q} (s : SectionBalance d) (n : ℕ) (x : P) : Sym :=
  ![(d.target.sectionAt n).curvatureCoeff x-(d.source.sectionAt n).curvatureCoeff x,
    (d.source.sectionAt n).density x*s.plus,-((d.source.sectionAt n).density x*s.minus)]

structure SectionFields (c : Cylinder) (q : ℕ → Zoom) (F : ℕ → P → Sym) : Prop where
  first : UniformJets 4 c.patch (fun n => (q n).a)
  second : UniformJets 4 c.patch (fun n => (q n).c)
  phase : UniformJets 4 c.patch (fun n => (q n).b)
  source : UniformJets 4 c.patch F

theorem section_fields {c q} (d : DevelopedReadings c q) (b : SectionBalance d) :
    SectionFields c q b.normalizedSource := by
  have s := section_quantities d.source b.source d.small
  have t := section_quantities d.target b.target d.small
  have op : IsOpen c.patch := isOpen_ball
  refine ⟨?_,?_,(t.connection.sub op s.connection).congrOn op (fun n x hx => (b.phase n x hx).symm),?_⟩
  · apply UniformJets.pi op; intro i
    exact (flux_symbol_jets op s.density t.speed s.metric b.source.metric_floor i).congrOn op
      fun n x hx => congrFun (b.first n x hx).symm i
  · apply UniformJets.pi op; intro i
    exact (flux_symbol_jets op s.density s.speed t.metric b.target.metric_floor i).congrOn op
      fun n x hx => congrFun (b.second n x hx).symm i
  · apply UniformJets.pi op; intro i
    fin_cases i
    · exact t.curvature.sub op s.curvature
    · exact s.density.mul op (UniformJets.const b.plus)
    · exact (s.density.mul op (UniformJets.const b.minus)).neg op

private lemma lower_limit {S : Set P} (op : IsOpen S) {a : ℕ → P → Sym} {A : Sym}
    (jets : UniformJets 4 S a) (lim : ∀ x∈S, Tendsto (fun n => a n x) atTop (𝓝 A)) {x : P} (hx : x∈S) :
    Tendsto (fun n => lowerCoeff (a n) x) atTop (𝓝 0) := by
  have l (i : Fin 3) (j : Fin 2) : Tendsto (fun n => partial₂ j (fun y => a n y i) x) atTop (𝓝 0) := by
    have df := first_limit_of_constant op (jets.lower.lower.map op (ContinuousLinearMap.proj i))
      (fun y hy => tendsto_pi_nhds.mp (lim y hy) i) hx
    simpa [partial₂] using ((ContinuousLinearMap.apply ℝ ℝ (basisVector j : P)).continuous.continuousAt.tendsto.comp df)
  apply tendsto_pi_nhds.mpr; intro j; fin_cases j
  · simpa [lowerCoeff,symRows] using (l 0 0).add (l 1 1)
  · simpa [lowerCoeff,symRows] using (l 1 0).add (l 2 1)

/-- Constructs the unscaled curl and both nonconservative readings, including
the source estimate and convergence of both lower-order fields to zero. -/
def SectionBalance.equations {c q} {d : DevelopedReadings c q} (b : SectionBalance d) : OrbitEquations c q := by
  let h := section_fields d b
  have nonzero {f : ℕ → P → ℝ} (s : Separated c.patch f) (n x) (hx : x∈c.patch) : f n x≠0 := by
    obtain ⟨a,pa,ha⟩ := s; exact abs_pos.mp (pa.trans_le (ha n x hx))
  refine ⟨fun n x => (q n).δ • b.normalizedSource n x,fun n => lowerCoeff (q n).a,fun n => lowerCoeff (q n).c,
    ?_,fun _ hx => lower_limit isOpen_ball h.first d.symbol₀ hx,
    fun _ hx => lower_limit isOpen_ball h.second d.symbol₁ hx,?_,?_,?_⟩
  · intro x hx
    obtain ⟨K,_,val⟩ := h.source.values
    refine ⟨K,Eventually.of_forall ?_⟩; intro n i
    change |(q n).δ * b.normalizedSource n x i| ≤ _
    rw [abs_mul,abs_of_pos (d.positive n),mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans (val n x hx)) (d.positive n).le
  · intro x hx n
    have cur := relative_curl (d.source.sectionAt n) (d.target.sectionAt n) ((q n).b)
      ((b.source.positions.regular n x hx).of_le (by decide)) ((b.target.positions.regular n x hx).of_le (by decide))
      (nonzero b.source.speed_floor n x hx) (nonzero b.target.speed_floor n x hx)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => b.phase n y hy)
    rw [cur]; change (q n).δ*_-(q n).δ*_=(q n).δ*(_-_); ring
  · intro x hx n
    have eq := divergence_reading _ _ ((h.first.regular n x hx).differentiableAt (by norm_num))
      ((h.phase.regular n x hx).differentiableAt (by norm_num))
    rw [b.forward n x hx] at eq
    exact eq_sub_of_add_eq eq.symm
  · intro x hx n
    have eq := divergence_reading _ _ ((h.second.regular n x hx).differentiableAt (by norm_num))
      ((h.phase.regular n x hx).differentiableAt (by norm_num))
    rw [b.reverse n x hx] at eq
    exact eq_sub_of_add_eq eq.symm

private def shiftEq {c q} (r : OrbitEquations c q) (N : ℕ) : OrbitEquations c (fun n => q (n+N)) :=
  ⟨fun n => r.source (n+N),fun n => r.lower₀ (n+N),fun n => r.lower₁ (n+N),
   fun x hx => by obtain ⟨A,ha⟩ := r.bound x hx; exact ⟨A,(tendsto_add_atTop_nat N).eventually ha⟩,
   fun x hx => (r.decay₀ x hx).comp (tendsto_add_atTop_nat N),fun x hx => (r.decay₁ x hx).comp (tendsto_add_atTop_nat N),
   fun x hx n => r.curl_eq x hx (n+N),fun x hx n => r.div₀_eq x hx (n+N),fun x hx n => r.div₁_eq x hx (n+N)⟩

private def shiftRead {c q} (h : ChartReadings c q) (N : ℕ) : ChartReadings c (fun n => q (n+N)) :=
  let s := tendsto_add_atTop_nat N
  ⟨h.small.comp s,fun n => h.positive (n+N),fun x hx => s.eventually (h.eigenvalue x hx),
   fun x hx => (h.horizontal_limit x hx).comp s,fun x hx => (h.speed_limit x hx).comp s,
   fun x hx => (h.first_variation x hx).comp s,fun x hx => (h.symbol₀ x hx).comp s,fun x hx => (h.symbol₁ x hx).comp s⟩

/-- Starting with the based developments and two weighted conservation laws,
obtain the three conclusions of H.1. The symbols may lose rank in a finite
prefix. Both denominator margins and the required derivative control are proved. -/
theorem phase_of_orbit_sections (c : Cylinder) (q : ℕ → Zoom) (shape : c.ShapeRegular)
    (d : DevelopedReadings c q) (b : SectionBalance d) :
    Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧
        C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.inner.patch := by
  have h := section_fields d b
  have op : IsOpen c.patch := isOpen_ball
  obtain ⟨rc,read⟩ := developed_readings c q shape d
  obtain ⟨η,pη,N,tail⟩ := symbol_tail (uniform_constant_on_ball h.first.lower.lower.lower d.symbol₀)
    (uniform_constant_on_ball h.second.lower.lower.lower d.symbol₁) shape.elliptic shape.symbol_det shape.independent
  let φ := fun n : ℕ => n+N
  have good (n x) (hx : x ∈ c.patch) := tail (φ n) (Nat.le_add_left ..) x hx
  let raw := shiftEq b.equations N
  let hr := shiftRead read N
  have aa (j : Fin 3) := h.first.map op (ContinuousLinearMap.proj j)
  have cc (j : Fin 3) := h.second.map op (ContinuousLinearMap.proj j)
  have jets : RawCoefficientJets raw := by
    refine ⟨fun j => (aa j).lower.reindex φ,fun j => (cc j).lower.reindex φ,
      fun j => (lower_jets op aa j).reindex φ,fun j => (lower_jets op cc j).reindex φ,?_,
      ⟨η,pη,fun n x hx => (good n x hx).2.2.1⟩,⟨η,pη,fun n x hx => (good n x hx).2.2.2⟩⟩
    intro j
    apply (((h.source.map op (ContinuousLinearMap.proj j)).lower.reindex φ).congrOn op)
    intro n x _
    change b.normalizedSource (φ n) x j = ((q (φ n)).δ * b.normalizedSource (φ n) x j) / (q (φ n)).δ
    field_simp [(d.positive (φ n)).ne']
  have ctrl := controlled_of_raw_jets raw jets hr.positive hr.small (fun n => h.phase.regular (φ n))
    (fun n x hx => ⟨(good n x hx).1,(good n x hx).2.1⟩)
  obtain ⟨amp,lo,hi,ψ,mono,e,unit,null,cvg⟩ := phase_of_measured_rows _ _ rc hr raw ctrl
  exact ⟨(tendsto_add_atTop_iff_nat N).mp amp,lo,hi,φ ∘ ψ,(show StrictMono φ from fun _ _ lt => Nat.add_lt_add_right lt N).comp mono,
    e,unit,null,cvg⟩

end
end Ericksen.Phase
