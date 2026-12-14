import Ericksen.MeridianLimits

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

/-- Reindex an actual angular band without changing its physical axis or radii. -/
def AngularBand.reindex {g p} (b : AngularBand g p) (φ : ℕ → ℕ) (mono : StrictMono φ) :
    AngularBand g (p ∘ φ) :=
  ⟨b.center,b.spin_ne,b.on_axis,b.inner,b.outer,b.positive,mono.tendsto_atTop.eventually b.radii,b.ordered⟩

/-- The compact-set phase convergence through two derivatives persists on
every increasing subsequence of the measured data. -/
theorem phase_subsequence {F : ℕ → P → P} {f : P → P} {U : Set P}
    (h : C2Converges F f U) {φ : ℕ → ℕ} (mono : StrictMono φ) :
    C2Converges (F ∘ φ) f U := by
  have keep {E : Type} [UniformSpace E] {H : ℕ → P → E} {h : P → E}
      (cv : TendstoUniformlyOn H h atTop U) : TendstoUniformlyOn (H ∘ φ) h atTop U := by
    exact fun ε he => mono.tendsto_atTop.eventually (cv ε he)
  exact ⟨keep h.value,keep h.first,keep h.second⟩

/-- Select based C² lifts of straightening Cartesian germs on the same
subsequence, and prove their developed jet limits. On the physical tail
the selected lifts are actual local inverses of the finite flow charts. -/
theorem straight_curve_lifts {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (φ : ℕ → ℕ) (mono : StrictMono φ)
    (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (X : ℕ → ℝ → V) (based : ∀ n,X n 0=0) (reg : ∀ n,ContDiffAt ℝ 2 (X n) 0)
    (v : V) (trans : ∀ a : ℝ,v≠a • q.v) (vel : Tendsto (fun n => deriv (X n) 0) atTop (𝓝 v))
    (acc : Tendsto (fun n => deriv (deriv (X n)) 0) atTop (𝓝 0)) :
    ∃ h : ℕ → ℝ → V,(∀ n,h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0) ∧
      (∀ᶠ n in atTop,(targetOrbitSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h n =ᶠ[𝓝 0] X n) ∧
      let G:=fun n => planar m.M m.K ∘ orbitProjection ∘ h n
      ∃ w : P,w≠0 ∧ Tendsto (fun n => deriv (G n) 0) atTop (𝓝 w) ∧
        Tendsto (fun n => deriv (deriv (G n)) 0) atTop (𝓝 0) := by
  classical
  let Good (n : ℕ) (h : ℝ → V):=h 0=sliceMap m.label ∧ ContDiffAt ℝ 2 h 0 ∧
    (targetOrbitSlice q m.toMarkedCylinder (φ n)).flowChart ∘ h =ᶠ[𝓝 0] X n
  have good : ∀ᶠ n in atTop,∃ h,Good n h := (mono.tendsto_atTop.eventually
    (finite_target_curve_lifts m D high)).mono fun n h => h _ (based n) (reg n)
  let h n : ℝ → V:=if v : ∃ h,Good n h then v.choose else fun _ => sliceMap m.label
  have chosen n (hn : ∃ h,Good n h) : Good n (h n):=by simpa only [h,dif_pos hn] using hn.choose_spec
  have all n : h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0:=by
    by_cases v : ∃ h,Good n h
    · exact ⟨(chosen n v).1,(chosen n v).2.1⟩
    · simp only [h,dif_neg v]; exact ⟨trivial,contDiffAt_const⟩
  have matchX:=good.mono (fun n hn => (chosen n hn).2.2)
  exact ⟨h,all,matchX,developed_lift_jets m D φ mono high X h v
    (fun n => ⟨based n,(all n).1⟩) (Eventually.of_forall fun n => (all n).2) matchX trans vel acc⟩

/-- For based physical meridian circles on a fixed off-axis target band,
construct finite lifts on a further phase subsequence. Eventual stationarity
of the unnormalized section reciprocal there forces its second derivative
to be eventually strictly positive in zoomed arclength. -/
theorem meridian_stationary_sign {d box g s t} {q : AnalyticTranslationTangent (d:=d) box g s t}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n))
      (targetOrbitSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D.radius/2)))
    (band : AngularBand t (fun n => (g n).point)) (R : ℝ) (r : 0<R) (θ : ℕ → ℝ) :
    let f n:=g (q.index (φ n))
    let X n:=curveZoom (markedMeridianCircle t band.center (f n).point R (θ n)) (f n).scale
    let Z n:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n)) (targetOrbitSlice q m.toMarkedCylinder (φ n))
    ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ ∃ h : ℕ → ℝ → V,
      (∀ n,h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0) ∧
      (∀ᶠ n in atTop,(targetOrbitSlice q m.toMarkedCylinder (φ (ψ n))).flowChart ∘ h n =ᶠ[𝓝 0] X (ψ n)) ∧
      let A n:=(Z (ψ n)).reciprocalAmplitude ∘ orbitProjection ∘ h n
      ((∀ᶠ n in atTop,deriv (A n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (A n)) 0) := by
  let f n:=g (q.index (φ n))
  let X n:=curveZoom (markedMeridianCircle t band.center (f n).point R (θ n)) (f n).scale
  let Z n:=sectionZoom (sourceOrbitSlice q m.toMarkedCylinder (φ n)) (targetOrbitSlice q m.toMarkedCylinder (φ n))
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have small : Tendsto (fun n => (f n).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
    ((high.comp q.increasing.tendsto_atTop).comp mono.tendsto_atTop)
  let b:=band.reindex (q.index ∘ φ) (q.increasing.comp mono)
  obtain ⟨reg,ψ,inc,v,_,trans,cv,ca⟩:=b.zoomed_meridian_subsequence
    (q.spatial_limit.comp mono.tendsto_atTop) R r θ _ nd small
  obtain ⟨h,all,agree,w,nw,vel,acc⟩:=straight_curve_lifts m D (φ ∘ ψ) (mono.comp inc) high
    (X ∘ ψ) (fun n => (reg (ψ n)).1) (fun n => (reg (ψ n)).2.contDiffAt) v trans cv ca
  obtain ⟨k,_,_,law⟩:=physical_stationary_law m D nz high (φ ∘ ψ) (mono.comp inc) e ne (phase_subsequence phase inc)
  refine ⟨ψ,inc,h,all,agree,?_⟩
  let γ n:=orbitProjection ∘ h n
  let A n:=(Z (ψ n)).reciprocalAmplitude ∘ γ n
  let m₀ n:=(Z (ψ n)).m m.label
  have positive n : 0<m₀ n:=add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sqrt_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr (nz _))))
  change ((∀ᶠ n in atTop,deriv (A n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (A n)) 0)
  intro crit
  have sign:=(law γ (fun n => by simp [γ,(all n).1,labels_slice])
    (fun n => orbitProjection.contDiff.contDiffAt.comp 0 (all n).2) w nw vel acc
    (crit.mono fun n hn => by
      change deriv (fun x => m₀ n*A n x) 0=0
      change deriv (A n) 0=0 at hn
      rw [deriv_const_mul_field,hn,mul_zero])).2
  filter_upwards [sign] with n hn
  change 0<deriv (deriv (fun x => m₀ n*A n x)) 0 at hn
  rw [deriv_const_mul_field',deriv_const_mul_field] at hn
  exact pos_of_mul_pos_right hn (positive n).le

end
end Ericksen.Plane
