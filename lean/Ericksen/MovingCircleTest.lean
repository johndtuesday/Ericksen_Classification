import Ericksen.MovingExteriorCurveJets
import Ericksen.MovingMeridianBand
import Ericksen.MovingSpiralProfile

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix OrbitPair

/-- Eventual stationarity of the measured reciprocal on a moving-axis
arclength circle gives an eventually positive second derivative. -/
theorem moving_meridian_stationary_sign {d box g} {s t : MovingMotion} {q : AnalyticTranslationTangent (d:=d) box g s.nominal t.nominal}
    {c} (m : AlignedCylinder c q.u q.v) (D : SliceDisk q m.toMarkedCylinder)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (φ : ℕ → ℕ) (mono : StrictMono φ) (e : P) (ne : e≠0)
    (phase : C2Converges (fun n => (sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n))
      (movingTargetSlice q m.toMarkedCylinder (φ n))).phase m.label) (fun _ => e) (ball m.label (D.radius/2)))
    (band : MovingRadialBand t (fun n => (g n).point)) (R : ℝ) (r : 0<R) (θ : ℕ → ℝ) :
    let f n:=g (q.index (φ n))
    let X n:=curveZoom (markedMeridianCircle (t.motion (q.index (φ n))) (band.center (q.index (φ n))) (f n).point R (θ n)) (f n).scale
    let Z n:=sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n)) (movingTargetSlice q m.toMarkedCylinder (φ n))
    ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ ∃ h : ℕ → ℝ → V,
      (∀ n,h n 0=sliceMap m.label ∧ ContDiffAt ℝ 2 (h n) 0) ∧
      (∀ᶠ n in atTop,(movingTargetSlice q m.toMarkedCylinder (φ (ψ n))).flowChart ∘ h n =ᶠ[𝓝 0] X (ψ n)) ∧
      let A n:=(Z (ψ n)).reciprocalAmplitude ∘ orbitProjection ∘ h n
      ((∀ᶠ n in atTop,deriv (A n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (A n)) 0) := by
  let f n:=g (q.index (φ n))
  let X n:=curveZoom (markedMeridianCircle (t.motion (q.index (φ n))) (band.center (q.index (φ n))) (f n).point R (θ n)) (f n).scale
  let Z n:=sectionZoom (movingSourceSlice q m.toMarkedCylinder (φ n)) (movingTargetSlice q m.toMarkedCylinder (φ n))
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have small : Tendsto (fun n => (f n).scale) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp
    ((high.comp q.increasing.tendsto_atTop).comp mono.tendsto_atTop)
  let b:=band.subsequence (q.index ∘ φ) (q.increasing.comp mono)
  obtain ⟨reg,ψ,inc,v,_,trans,cv,ca⟩:=moving_circle_straight b
    (q.spatial_limit.comp mono.tendsto_atTop) R r θ _ nd small
  obtain ⟨h,all,agree,w,nw,vel,acc⟩:=moving_straight_curve_lifts m D (φ ∘ ψ) (mono.comp inc) high
    (X ∘ ψ) (fun n => (reg (ψ n)).1) (fun n => (reg (ψ n)).2.contDiffAt) v trans cv ca
  obtain ⟨k,_,_,law⟩:=moving_stationary_law m D nz high (φ ∘ ψ) (mono.comp inc) e ne (phase_subsequence phase inc)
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

/-- Along a physical high-bracket sequence in a moving family, the intrinsic reciprocal and bracket times its inverse square diverge on a common subsequence. The stationary second derivative is positive in physical arclength. -/
theorem moving_circle_test (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : ℕ → BasedFrame d)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (s t : MovingMotion) (u v : V) (nu : u≠0) (nv : v≠0) (acc : s.nominal.rotation u≠0)
    (su : Tendsto (fun n=>(s.motion n).field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u))
    (tv : Tendsto (fun n=>(t.motion n).field (g n).point) atTop (𝓝 v))
    (push : ∀ n,forwardMatch (g n) (s.motion n) (t.motion n))
    (band : MovingRadialBand t (fun n=>(g n).point)) (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (g n).chart) (s.motion n) (g n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (g n).chart) (t.motion n) (g n).point=minus)
    (R : ℝ) (pr : 0<R) (θ : ℕ → ℝ) :
    ∃ ι : ℕ → ℕ,StrictMono ι ∧
      let F n:=circleReciprocal (g (ι n)) (s.motion (ι n)) (t.motion (ι n)) (band.center (ι n)) R (θ (ι n))
      Tendsto (fun n => F n 0) atTop atTop ∧
      Tendsto (fun n => ‖brackets (g (ι n)).state‖*(F n 0)⁻¹^2) atTop atTop ∧
      ((∀ᶠ n in atTop,deriv (F n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (F n)) 0) := by
  obtain ⟨box,get⟩:=moving_spiral_profile iso pos inj
  obtain ⟨q,_,_,a,m,D,i,j,k,_,_,_,large,φ,mono,e,unit,_,phase,_⟩:=
    get g s t u v nu nv acc nz high su tv push plus minus sp tp
  have ne : e≠0:=by intro h; rw [h,norm_zero] at unit; norm_num at unit
  obtain ⟨rr,bb,_⟩:=moving_amplitude_bounds m D nz high φ mono e ne phase large
  obtain ⟨ψ,inc,h,base,matchX,sign⟩:=moving_meridian_stationary_sign m D nz high φ mono e ne phase band R pr
    (fun n => θ (q.index (φ n)))
  let ι:=q.index ∘ φ ∘ ψ
  let f n:=g (ι n)
  let S n:=movingSourceSlice q m.toMarkedCylinder (φ (ψ n))
  let T n:=movingTargetSlice q m.toMarkedCylinder (φ (ψ n))
  let Z n:=sectionZoom (S n) (T n)
  let C n:=markedMeridianCircle (t.motion (ι n)) (band.center (ι n)) (f n).point R (θ (ι n))
  let F n:=circleReciprocal (f n) (s.motion (ι n)) (t.motion (ι n)) (band.center (ι n)) R (θ (ι n))
  let A n:=(Z n).reciprocalAmplitude ∘ orbitProjection ∘ h n
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have mark n : C n 0=(f n).point:=markedMeridianCircle_based .. 
  have restore n r : (f n).point+(f n).scale • curveZoom (C n) (f n).scale r=C n ((f n).scale*r):=by
    simp [curveZoom,smul_smul,mul_inv_cancel₀ (nd n),mark]
  have intrinsic:=(mono.comp inc).tendsto_atTop.eventually (moving_intrinsic_germ m D nz high (fun n=>inverse_push_germ _ (s.motion n) (t.motion n) (push n)))
  have agree : ∀ᶠ n in atTop,A n =ᶠ[𝓝 0] fun r => F n ((f n).scale*r):=by
    filter_upwards [matchX,intrinsic] with n physical eq
    have ch : Tendsto (h n) (𝓝 0) (𝓝 (sliceMap m.label)):=(base n).1 ▸ (base n).2.continuousAt.tendsto
    filter_upwards [ch.eventually eq,physical] with r he hx
    change intrinsicReciprocal (f n).chart (s.motion (ι n)) (t.motion (ι n)) ((f n).point+(f n).scale • (T n).flowChart (h n r))=A n r at he
    change (T n).flowChart (h n r)=curveZoom (C n) (f n).scale r at hx
    rw [hx,restore] at he; exact he.symm
  have val : ∀ᶠ n in atTop,(Z n).reciprocalAmplitude m.label=F n 0:=agree.mono fun n h₀ => by
    have at0:=h₀.self_of_nhds
    simpa only [A,Function.comp_apply,(base n).1,labels_slice,mul_zero] using at0
  refine ⟨ι,q.increasing.comp (mono.comp inc),(rr.comp inc.tendsto_atTop).congr' val,
    (bb.comp inc.tendsto_atTop).congr' (val.mono fun n eq => congrArg (fun v : ℝ => ‖brackets (f n).state‖*v⁻¹^2) eq),?_⟩
  have jets:=agree.mono (fun n he => arclength_dilation_jets (F n) (A n) (f n).scale (nd n) he)
  intro crit
  have ac : ∀ᶠ n in atTop,deriv (A n) 0=0:=(jets.and crit).mono fun n hn => by rw [hn.1.1,hn.2,mul_zero]
  filter_upwards [sign ac,jets] with n hp eq
  change 0<deriv (deriv (A n)) 0 at hp
  rw [eq.2] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

end
end Ericksen.Plane.ScrewExterior
