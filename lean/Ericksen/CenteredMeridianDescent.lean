import Ericksen.IntrinsicCenteredMeridian

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- Reading cylindrical radius and height annihilates an infinitesimal
centered rotation at every off-axis point, for any signed rate. -/
theorem cylindrical_rotation_projection {x : V} (regular : 0<(x 0)^2+(x 1)^2) (k : ℝ) :
    fderiv ℝ cylindricalReading x ((Meridian.axisRotation k).field x)=0 := by
  have a := (cylindrical_euler_projection regular k 0).2
  have b := (cylindrical_euler_projection regular k 1).2
  simp only [zero_smul,add_zero] at a
  rw [one_smul,map_add,a] at b
  exact add_eq_left.mp b

/-- A vector reading whose longitude partial vanishes on a parameter
germ agrees throughout that germ with its zero-longitude section. -/
theorem longitude_section_descent {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : V → A) {p : P}
    (flat : ∀ᶠ q in 𝓝 (meridianEmbedding p),DifferentiableAt ℝ g q ∧ fderiv ℝ g q (basisVector 1)=0) :
    g =ᶠ[𝓝 (meridianEmbedding p)] fun q => g (meridianEmbedding (Meridian.radiusHeight q)) := by
  let o := meridianEmbedding p
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp flat
  have near := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x:=o) hr)
  have mark : meridianEmbedding (Meridian.radiusHeight o)=o := by
    ext i; fin_cases i <;> simp [o,meridianEmbedding,Meridian.radiusHeight]
  have ct := meridianEmbedding.continuous.comp Meridian.radiusHeight.continuous
  filter_upwards [near,ct.continuousAt.eventually (show Metric.ball o r ∈ 𝓝 (meridianEmbedding (Meridian.radiusHeight o)) by rw [mark]; exact near)] with q hq hs
  let b := meridianEmbedding (Meridian.radiusHeight q)
  let path := AffineMap.lineMap (k:=ℝ) b q
  have h (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (g ∘ path) 0 t := by
    obtain ⟨dg,zero⟩ := sub ((convex_ball o r).lineMap_mem hs hq ht)
    have v : q-b=q 1 • basisVector 1 := by ext i; fin_cases i <;> simp [b,meridianEmbedding,Meridian.radiusHeight,basisVector]
    simpa only [v,map_smul,zero,smul_zero] using dg.hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a:=b) (b:=q) (x:=t))
  have eq := (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜:=ℝ)
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht)
      (h t ht).differentiableAt,(h t ht).hasFDerivAt.fderiv]; ext; simp)
    (x:=1) (y:=0) (by constructor <;> norm_num) (by constructor <;> norm_num)
  simpa [path,Function.comp_def] using eq

theorem source_meridian_section (p : P) : F3.source (meridianEmbedding p)=meridianEmbedding p := by
  ext i; fin_cases i <;> simp [meridianEmbedding,F3.source,cyl]

theorem cylindrical_longitude_column (z : V) :
    fderiv ℝ F3.source z (basisVector 1)=(Meridian.axisRotation 1).field (F3.source z) := by
  rw [←mat_action,F3.source_jac,←mulVec_mulVec,Meridian.axis_rotation_field]
  ext i; fin_cases i <;> simp [basisVector,F3.rotation,F3.scaleColumns,F3.source,cyl,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]

/-- Cylindrical coordinates preserve radius and height for positive radius. -/
theorem cylindrical_source_reading {q : V} (hr : 0≤q 0) : cylindricalReading (F3.source q)=Meridian.radiusHeight q := by
  ext i; fin_cases i
  · change Real.sqrt ((q 0*Real.cos (q 1))^2+(q 0*Real.sin (q 1))^2)=q 0
    rw [mul_pow,mul_pow,←mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hr]
  · rfl

/-- A matched rotation and off-axis placement produce a genuine
two-dimensional quotient on a Cartesian neighborhood of the mark. -/
theorem rotation_meridian_descent {F : V → V} {p : P} (k : ℝ) (pr : 0<p 0)
    (df : ∀ᶠ x in 𝓝 (meridianEmbedding p),DifferentiableAt ℝ F x)
    (off : 0<(F (meridianEmbedding p) 0)^2+(F (meridianEmbedding p) 1)^2)
    (rot : ∀ᶠ x in 𝓝 (meridianEmbedding p),fderiv ℝ F x ((Meridian.axisRotation 1).field x)=(Meridian.axisRotation k).field (F x)) :
    cylindricalReading ∘ F =ᶠ[𝓝 (meridianEmbedding p)] (cylindricalReading ∘ F ∘ meridianEmbedding) ∘ cylindricalReading := by
  let o := meridianEmbedding p
  let g := cylindricalReading ∘ F ∘ F3.source
  have cf := df.self_of_nhds.continuousAt
  have c (i : Fin 3) : ContinuousAt (fun z => F z i) o := (continuous_apply i).continuousAt.comp (f:=F) cf
  have pos : ∀ᶠ x in 𝓝 o,0<(F x 0)^2+(F x 1)^2 := (((c 0).pow 2).add ((c 1).pow 2)).eventually (lt_mem_nhds off)
  have pull : Tendsto F3.source (𝓝 o) (𝓝 o) := by
    have h := (F3.source_smooth o).continuousAt.tendsto
    rwa [show F3.source o=o from source_meridian_section p] at h
  have flat : ∀ᶠ q in 𝓝 o,DifferentiableAt ℝ g q ∧ fderiv ℝ g q (basisVector 1)=0 := by
    filter_upwards [pull.eventually df,pull.eventually pos,pull.eventually rot] with q d r m
    have src := (F3.source_smooth q).differentiableAt le_rfl
    have read := (cylindrical_euler_projection r k 0).1
    refine ⟨read.comp q (d.comp q src),?_⟩
    change fderiv ℝ (cylindricalReading ∘ F ∘ F3.source) q _=0
    rw [fderiv_comp q read (d.comp q src),fderiv_comp q d src]
    simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,cylindrical_longitude_column,m,cylindrical_rotation_projection r k]
  have germ := longitude_section_descent g flat
  rw [←source_meridian_section p,←F3.source_map_nhds o pr]
  change ∀ᶠ q in 𝓝 o,cylindricalReading (F (F3.source q))=cylindricalReading (F (meridianEmbedding (cylindricalReading (F3.source q))))
  filter_upwards [germ,(continuousAt_apply (x:=o) (i:=0)).eventually (lt_mem_nhds pr)] with q h hq
  change _=cylindricalReading (F (F3.source (meridianEmbedding (Meridian.radiusHeight q)))) at h
  rwa [cylindrical_source_reading (le_of_lt hq),←source_meridian_section (Meridian.radiusHeight q)]

end
end Ericksen.Plane
