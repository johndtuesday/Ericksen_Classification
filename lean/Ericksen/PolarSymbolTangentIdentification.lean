import Ericksen.PolarRecoveredCylinderBlock
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On the interior log disk, two pressure symbols and vanishing horizontal
phase uniquely recover the entire material tensor in cylindrical coordinates.
The oriented entries depend only on the limiting symbols and signed height. -/
theorem pole_symbol_identifies_tensor {d c q U w S e} (g : DevelopedPolarFamily d c q U w S)
    (P : PoleMatchedDevelopment g) (ctl : PoleLinearControl g e)
    (δ h : ℕ → ℝ) (k : ℕ → ℤ) {H α : ℝ} {C : Sym} (nh : H≠0) (na : α≠0)
    (pd : ∀ n,0<δ n) (rate : Tendsto δ atTop (𝓝 0)) (height : Tendsto h atTop (𝓝 H))
    (sign : ∀ᶠ n in atTop,3/4≤|h n| ∧ 0<Real.cos e*h n)
    (p : Phase.P) (hp : p∈poleLogDisk (Real.log (3/2))) (L : Mat)
    (cv : Tendsto (fun n => (poleZoomStrain g (δ n) (h n) (k n) (sliceMap p) : Mat)) atTop (𝓝 L))
    (first : Tendsto (fun n => (poleZoomSymbols g (δ n) (h n) (k n) p).1) atTop (𝓝 (α • (![1,0,1]:Sym))))
    (second : Tendsto (fun n => (poleZoomSymbols g (δ n) (h n) (k n) p).2) atTop (𝓝 C)) :
    let W:=α/H
    let G:=(H/(H^2*W)) • polePackedCof C
    poleCylTensor (p 1) L.adjugate=!![G 0,G 1,0;G 1,G 2,0;0,0,W/H^2] := by
  intro W G
  let Y:=polarRulerGenerator c.material U
  let s n:=properOrbitReading Y (poleSourceSection (δ n) (h n)) p
  let t n:=properOrbitReading c.spatial (poleTargetSectionAt g (δ n) (h n) (k n) p) p
  let Z n : Mat:=poleZoomStrain g (δ n) (h n) (k n) (sliceMap p)
  let M:=L.adjugate
  let V₀ : V:=H • basisVector 2
  let Vn n:=(s n).velocity p
  let a:=Real.exp (2*p 0)
  have pa : 0<a := Real.exp_pos _
  have co (n) := pole_zoom_gram_cofactor g (δ n) (h n) (k n) (sliceMap p)
  have mat : Tendsto (fun n => (Z n)⁻¹) atTop (𝓝 M) :=
    (continuous_id.matrix_adjugate.continuousAt.tendsto.comp cv).congr fun n => (co n).1.symm
  have sym : M.transpose=M := by
    have v : Tendsto (fun n => (Z n).adjugate) atTop (𝓝 M) := continuous_id.matrix_adjugate.continuousAt.tendsto.comp cv
    have tr : Continuous (fun a : Mat => a.transpose) := continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
    exact tendsto_nhds_unique ((tr.continuousAt.tendsto.comp v).congr fun n => (co n).2) v
  have vel : Tendsto Vn atTop (𝓝 V₀) := pole_source_velocity_tendsto _ _ P.ort P.det _ P.spin (P.source ▸ c.source_zero) _ _ rate height p
  have rd (n) := pole_target_point_readings g P.source P.target P.ort P.det P.spin P.physical (pd n) (h n) (k n) p
  let A:=dot V₀ (M.mulVec V₀)
  have tgt : Tendsto (fun n => (t n).speed p) atTop (𝓝 A) :=
    (pole_matrix_pair_limit mat vel vel).congr fun n => (rd n).2.1.symm
  have den : Tendsto (fun n => (t n).density p) atTop (𝓝 (a*H)) := by
    have ha : a=(Real.exp (p 0))^2 := by simp [a,two_mul,Real.exp_add,pow_two]
    rw [ha,mul_comm];exact (height.mul_const _).congr fun n => (rd n).1.symm
  have sr:=pole_source_metric_limits _ _ P.ort P.det _ P.spin (P.source ▸ c.source_zero) δ h nh rate height univ
  obtain ⟨fixed,positive,met⟩:=pole_two_symbols_recover (s:=s) (t:=t) p pa nh na (sr.speed p trivial)
    (sr.density p trivial) (sr.metric p trivial) tgt den first second
  have vn (n) : Y.field (tubeLogPosition (poleZoomLabel (δ n) (h n) (k n) (sliceMap p)))=Vn n := by
    rw [←pole_source_restores (pd n) (h n) (k n) p];exact (proper_reading_velocity _ _ _).symm
  have sq : dot V₀ V₀=H^2 := by simp [V₀,dot,basisVector,Fin.sum_univ_three,pow_two]
  have along:=pole_gram_phase_tendsto mat vel (sq.trans_ne (pow_ne_zero 2 nh)) positive.ne'
  have measured (n) : poleDevelopedCartesian g (poleZoomLabel (δ n) (h n) (k n) (sliceMap p))=
      poleGramPhase (Z n)⁻¹ (Vn n) := by
    rw [pole_developed_gram_phase g P.source P.target P.ort P.det P.spin P.physical,vn];rfl
  have zero := tendsto_nhds_unique (along.congr fun n => (measured n).symm)
    (pole_zoom_cartesian_vanish g ctl δ h k pd rate sign p hp)
  have axis := pole_zero_phase_axis M H nh positive.ne' zero
  have val : A=H^2*M 2 2 := by simp [A,V₀,dot,mulVec,dotProduct,basisVector,Fin.sum_univ_three,pow_two];ring
  have axial : M 2 2=W/H^2 := (eq_div_iff (pow_ne_zero 2 nh)).mpr (by change _=α/H;rw [←fixed,val,mul_comm])
  have pk : 0<M 2 2 := pos_of_mul_pos_right (val ▸ positive) (sq_nonneg H)
  have actual:=pole_target_metric_limit g P.source P.target P.ort P.det P.spin P.physical δ h k nh pd rate height p M pk sym axis mat
  have agree:=tendsto_nhds_unique actual.2.2 met
  rw [fixed] at agree
  rw [←axial]
  exact pole_cyl_recover_entries M p _ G sym axis agree
end
end Ericksen.Plane.Dilation
