import Ericksen.FiniteReciprocalGerm

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Metric Local Phase Frame

private theorem deriv_dilate (F : ℝ → ℝ) (δ : ℝ) (nd : δ≠0) (r : ℝ) :
    deriv (fun x => F (δ*x)) r=δ*deriv F (δ*r) := by
  have lin (k x : ℝ) : HasDerivAt (fun u => k*u) k x:=by simpa using (hasDerivAt_id x).const_mul k
  by_cases df : DifferentiableAt ℝ F (δ*r)
  · simpa [mul_comm] using (df.hasDerivAt.comp r (lin δ r)).deriv
  have no : ¬DifferentiableAt ℝ (fun x => F (δ*x)) r:=by
    intro h
    have back:=lin δ⁻¹ (δ*r)
    have at_r : δ⁻¹*(δ*r)=r:=by rw [←mul_assoc,inv_mul_cancel₀ nd,one_mul]
    have forward : (fun x => F (δ*x)) ∘ (fun x => δ⁻¹*x)=F:=by
      funext x; simp only [Function.comp_apply,←mul_assoc,mul_inv_cancel₀ nd,one_mul]
    exact df (forward ▸ (at_r.symm ▸ h).comp (δ*r) back.differentiableAt)
  rw [deriv_zero_of_not_differentiableAt no,deriv_zero_of_not_differentiableAt df,mul_zero]

/-- If the finite reading along a lift agrees with the physical reading in
zoomed arclength, its derivatives at the mark multiply by δ and δ². Only
germ equality and a nonzero dilation are needed for these derivative identities. -/
theorem arclength_dilation_jets (F A : ℝ → ℝ) (δ : ℝ) (nd : δ≠0)
    (agree : A =ᶠ[𝓝 0] fun r => F (δ*r)) :
    deriv A 0=δ*deriv F 0 ∧ deriv (deriv A) 0=δ^2*deriv (deriv F) 0 := by
  have rule : deriv (fun x => F (δ*x))=fun r => δ*deriv F (δ*r):=funext (deriv_dilate F δ nd)
  constructor
  · rw [agree.deriv_eq,rule]; simp only [mul_zero]
  · rw [agree.deriv.deriv_eq,rule,deriv_const_mul_field,deriv_dilate (deriv F) δ nd,mul_zero,pow_two,mul_assoc]

/-- The intrinsic physical reciprocal observed in original arclength along
the actual meridian circle through this marked Cartesian frame. -/
def circleReciprocal {d} (f : BasedFrame d) (s t : Generator 0) (center : V) (R θ : ℝ) : ℝ → ℝ :=
  intrinsicReciprocal f.chart s t ∘ markedMeridianCircle t center f.point R θ

/-- On any physical high-bracket sequence in a fixed target angular band,
the intrinsic reciprocal and B times its inverse square diverge on a common
subsequence. Eventual physical stationarity there implies eventual strict
positivity of the second derivative in original circle arclength. -/
theorem intrinsic_circle_subsequence (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : ℕ → BasedFrame d)
    (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop)
    (s t : Generator 0) (ε B : ℝ) (pe : 0<ε)
    (speeds : ∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B)
    (push : ∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)=
      t.field (placed (g n).chart x))
    (band : AngularBand t (fun n => (g n).point)) (plus minus : ℝ)
    (sp : ∀ n,forceSlope (placed (g n).chart) s (g n).chart.base.coords=plus)
    (tp : ∀ n,forceSlope (inverseCoord (g n).chart) t (g n).point=minus)
    (R : ℝ) (pr : 0<R) (θ : ℕ → ℝ) :
    ∃ ι : ℕ → ℕ,StrictMono ι ∧
      let F n:=circleReciprocal (g (ι n)) s t band.center R (θ (ι n))
      Tendsto (fun n => F n 0) atTop atTop ∧
      Tendsto (fun n => ‖brackets (g (ι n)).state‖*(F n 0)⁻¹^2) atTop atTop ∧
      ((∀ᶠ n in atTop,deriv (F n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (F n)) 0) := by
  obtain ⟨box,get⟩:=high_bracket_physical_phase d iso pos inj
  obtain ⟨q,a,m,D,i,j,k,_,_,_,large,φ,mono,e,unit,_,phase⟩:=
    get g nz high s t ε B pe speeds push (Or.inr ⟨band⟩) plus minus sp tp
  have ne : e≠0:=by intro h; rw [h,norm_zero] at unit; norm_num at unit
  obtain ⟨rr,bb,_⟩:=marked_amplitude_bounds m D nz high φ mono e ne phase large
  obtain ⟨ψ,inc,h,base,matchX,sign⟩:=meridian_stationary_sign m D nz high φ mono e ne phase band R pr
    (fun n => θ (q.index (φ n)))
  let ι:=q.index ∘ φ ∘ ψ
  let f n:=g (ι n)
  let S n:=sourceOrbitSlice q m.toMarkedCylinder (φ (ψ n))
  let T n:=targetOrbitSlice q m.toMarkedCylinder (φ (ψ n))
  let Z n:=sectionZoom (S n) (T n)
  let C n:=markedMeridianCircle t band.center (f n).point R (θ (ι n))
  let F n:=circleReciprocal (f n) s t band.center R (θ (ι n))
  let A n:=(Z n).reciprocalAmplitude ∘ orbitProjection ∘ h n
  have nd n : (f n).scale≠0:=inv_ne_zero (norm_ne_zero_iff.mpr (nz _))
  have mark n : C n 0=(f n).point:=markedMeridianCircle_based .. 
  have restore n r : (f n).point+(f n).scale • curveZoom (C n) (f n).scale r=C n ((f n).scale*r):=by
    simp [curveZoom,smul_smul,mul_inv_cancel₀ (nd n),mark]
  have intrinsic:=(mono.comp inc).tendsto_atTop.eventually (intrinsic_reciprocal_of_forward m D nz high push)
  have agree : ∀ᶠ n in atTop,A n =ᶠ[𝓝 0] fun r => F n ((f n).scale*r):=by
    filter_upwards [matchX,intrinsic] with n physical eq
    have ch : Tendsto (h n) (𝓝 0) (𝓝 (sliceMap m.label)):=(base n).1 ▸ (base n).2.continuousAt.tendsto
    filter_upwards [ch.eventually eq,physical] with r he hx
    change intrinsicReciprocal (f n).chart s t ((f n).point+(f n).scale • (T n).flowChart (h n r))=A n r at he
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
end Ericksen.Plane
