import Ericksen.RegularTilt

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Metric Local Compatibility Cartesian
open scoped ContDiff

/-- Connected level sets give a differentiable one-variable profile at a
submersion point, including at a double root of the curl quadratic. -/
theorem regular_level_profile {U : Set V} (op : IsOpen U) {o : V} (mark : o∈U)
    (τ a : V → ℝ) (reg : ContDiffAt ℝ 1 τ o) (sm : ContDiffAt ℝ 1 a o)
    (nz : fderiv ℝ τ o≠0)
    (levels : ∀ (S : Set V), IsPreconnected S → S⊆U → (∀ x∈S,∀ y∈S,τ x=τ y) →
      ∀ x∈S,∀ y∈S,a x=a y) :
    ∃ A : ℝ → ℝ, ContDiffAt ℝ 1 A (τ o) ∧ a =ᶠ[𝓝 o] A ∘ τ := by
  let L := fderiv ℝ τ o
  obtain ⟨v,nv⟩ : ∃ v : V,L v≠0 := by
    by_contra! h; apply nz; ext w; exact h w
  let e := (L v)⁻¹ • v
  have unit : L e=1 := by simp [e,nv]
  let F := fun x : V => x+(τ x-L x) • e
  have smooth : ContDiffAt ℝ 1 F o := contDiffAt_id.add ((reg.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have der : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) o := by
    have d : HasFDerivAt (fun x => τ x-L x) (0 : V →L[ℝ] ℝ) o := by
      simpa [L] using ((reg.differentiableAt le_rfl).hasFDerivAt.sub L.hasFDerivAt)
    have zero : (0 : V →L[ℝ] ℝ).smulRight e=0 := by ext; simp
    simpa only [zero,add_zero] using (hasFDerivAt_id o).add (d.smul_const e)
  have h := smooth.hasStrictFDerivAt' der (by norm_num)
  let φ := (h.toPartialHomeomorph F).restrOpen U op
  have orig : o∈φ.source := ⟨h.mem_toPartialHomeomorph_source,mark⟩
  have fout : F o∈φ.target := φ.map_source orig
  have rt : φ.symm (F o)=o := φ.left_inv orig
  have idF : (φ : V → V)=F := rfl
  have sinv : ContDiffAt ℝ 1 φ.symm (F o) := φ.contDiffAt_symm fout (rt.symm ▸ der) (rt.symm ▸ smooth)
  have value (x : V) : L (F x)=τ x := by simp [F,unit]
  let line := fun z : ℝ => F o+(z-τ o) • e
  have base : line (τ o)=F o := by simp [line]
  have sec (z) : L (line z)=z := by simp [line,unit,value]
  have sl : ContDiff ℝ 1 line := contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  let A := a ∘ φ.symm ∘ line
  have ct : ContDiffAt ℝ 1 A (τ o) := by
    have inv : ContDiffAt ℝ 1 φ.symm (line (τ o)) := base.symm ▸ sinv
    have atA : ContDiffAt ℝ 1 a ((φ.symm ∘ line) (τ o)) := by rw [Function.comp_apply,base,rt]; exact sm
    exact atA.comp _ (inv.comp _ sl.contDiffAt)
  obtain ⟨r,pr,bd⟩ := Metric.mem_nhds_iff.mp (φ.open_target.mem_nhds fout)
  have BL : ball (F o) r∈𝓝 (F o) := ball_mem_nhds _ pr
  have ln : ContinuousAt (line ∘ τ) o := sl.continuous.continuousAt.comp reg.continuousAt
  refine ⟨A,ct,?_⟩
  filter_upwards [φ.open_source.mem_nhds orig,smooth.continuousAt.tendsto.eventually BL,
    ln.tendsto.eventually (show ball (F o) r∈𝓝 ((line ∘ τ) o) by rw [Function.comp_apply,base]; exact BL)] with x hx fx lx
  let S := ball (F o) r ∩ L ⁻¹' {τ x}
  have conn : IsPreconnected S := ((convex_ball _ _).inter ((convex_singleton (τ x)).linear_preimage L.toLinearMap)).isPreconnected
  have sub : S⊆φ.target := fun _ h => bd h.1
  have inside : φ.symm '' S ⊆ U := by rintro _ ⟨w,hw,rfl⟩; exact (φ.map_target (sub hw)).2
  have read (w) (hw : w∈S) : τ (φ.symm w)=τ x := by
    rw [← value,← idF,φ.right_inv (sub hw)]; exact hw.2
  have c := levels (φ.symm '' S) (conn.image _ (φ.continuousOn_symm.mono sub)) inside
    (by rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩; exact (read w hw).trans (read v hv).symm)
  exact c x ⟨F x,⟨fx,value x⟩,φ.left_inv hx⟩ _ ⟨line (τ x),⟨lx,sec _⟩,rfl⟩

end
end Ericksen.Tilt
