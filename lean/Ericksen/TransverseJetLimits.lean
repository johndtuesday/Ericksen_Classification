import Ericksen.PhysicalCurveLifts

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame

/-- A fixed transverse plane and convergent orbit directions recover both
components of a convergent Cartesian vector, even if the decomposition
is given only eventually. -/
theorem transverse_components (E : P →L[ℝ] V) (N : V →L[ℝ] ℝ) (B : V →L[ℝ] P)
    (normal : ∀ z,N (E z)=0) (left : ∀ z,B (E z)=z)
    {Y X : ℕ → V} {z : ℕ → P} {s : ℕ → ℝ} {u v : V}
    (cy : Tendsto Y atTop (𝓝 u)) (cx : Tendsto X atTop (𝓝 v)) (nz : N u≠0)
    (eq : ∀ᶠ n in atTop,X n=E (z n)+s n • Y n) :
    ∃ w a,Tendsto z atTop (𝓝 w) ∧ Tendsto s atTop (𝓝 a) ∧ v=E w+a • u := by
  have yn:=N.continuous.continuousAt.tendsto.comp cy
  have xn:=N.continuous.continuousAt.tendsto.comp cx
  have away:=yn.eventually (isOpen_ne.mem_nhds nz)
  have time : Tendsto s atTop (𝓝 (N v/N u)) := by
    apply (xn.div yn nz).congr'
    filter_upwards [eq,away] with n h hn
    change N (X n)/N (Y n)=_
    change N (Y n)≠0 at hn
    rw [h,map_add,normal,zero_add,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  have raw:=cx.sub (time.smul cy)
  have label : Tendsto z atTop (𝓝 (B (v-(N v/N u) • u))) := by
    apply (B.continuous.continuousAt.tendsto.comp raw).congr'
    filter_upwards [eq] with n h
    change B (X n-s n • Y n)=_
    rw [h,add_sub_cancel_right,left]
  refine ⟨_,_,label,time,?_⟩
  exact tendsto_nhds_unique cx (((E.continuous.continuousAt.tendsto.comp label).add (time.smul cy)).congr' (eq.mono fun _ h => h.symm))

/-- Recover a nonzero developed velocity and zero acceleration from the two
exact finite flow identities. Bounded orbital and planar velocities make
both scaled rotation terms in the acceleration tend to zero. -/
theorem transverse_flow_limits (E : P →L[ℝ] V) (N : V →L[ℝ] ℝ) (B : V →L[ℝ] P)
    (normal : ∀ z,N (E z)=0) (left : ∀ z,B (E z)=z) (Ω : V →L[ℝ] V)
    {Y x y : ℕ → V} {v a : ℕ → P} {s t δ : ℕ → ℝ} {u w : V}
    (cy : Tendsto Y atTop (𝓝 u)) (nz : N u≠0) (scale : Tendsto δ atTop (𝓝 0))
    (speed : Tendsto x atTop (𝓝 w)) (acc : Tendsto y atTop (𝓝 0)) (trans : ∀ k : ℝ,w≠k • u)
    (first : ∀ᶠ n in atTop,x n=E (v n)+s n • Y n)
    (second : ∀ᶠ n in atTop,y n=E (a n)+t n • Y n+
      s n • (δ n • Ω (E (v n)))+s n • (δ n • Ω (E (v n)+s n • Y n))) :
    ∃ e : P,e≠0 ∧ Tendsto v atTop (𝓝 e) ∧ Tendsto a atTop (𝓝 0) := by
  obtain ⟨e,k,ce,ck,decomp⟩:=transverse_components E N B normal left cy speed nz first
  have ne : e≠0:=by intro h; rw [h,map_zero,zero_add] at decomp; exact trans k decomp
  have ev:=E.continuous.continuousAt.tendsto.comp ce
  have spin₁:=ck.smul (scale.smul (Ω.continuous.continuousAt.tendsto.comp ev))
  have spin₂:=ck.smul (scale.smul (Ω.continuous.continuousAt.tendsto.comp (ev.add (ck.smul cy))))
  let residual n:=y n-s n • (δ n • Ω (E (v n)))-s n • (δ n • Ω (E (v n)+s n • Y n))
  have cr : Tendsto residual atTop (𝓝 0):=by
    simpa only [zero_smul,smul_zero,sub_zero] using (acc.sub spin₁).sub spin₂
  have eq : ∀ᶠ n in atTop,residual n=E (a n)+t n • Y n :=second.mono (fun n h => by dsimp [residual]; rw [h]; abel)
  obtain ⟨a₀,t₀,ca,_,ha⟩:=transverse_components E N B normal left cy cr nz eq
  have h:=congrArg N ha
  simp only [map_zero,map_add,normal,zero_add,map_smul,smul_eq_mul] at h
  have ht:=(mul_eq_zero.mp h.symm).resolve_right nz
  rw [ht,zero_smul,add_zero] at ha
  have hb:=congrArg B ha
  rw [map_zero,left] at hb
  exact ⟨e,ne,ce,hb ▸ ca⟩

end
end Ericksen.Plane
