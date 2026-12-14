import Ericksen.ScrewSectionMeasurements

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Phase Ericksen.Local
noncomputable section

/-- Curl of the two measured vertical work components. Mixed coordinate jets
of both angle and height cancel, leaving the measured transverse shift derivative. -/
theorem screw_section_work_curl {r θ h E F b Q : P → ℝ} {ω τ : ℝ} {p : P}
    (dr : DifferentiableAt ℝ r p) (st : ContDiffAt ℝ 2 θ p) (sh : ContDiffAt ℝ 2 h p)
    (db : DifferentiableAt ℝ b p) (dQ : DifferentiableAt ℝ Q p)
    (gram : ∀ᶠ y in 𝓝 p,screwSectionGram r θ h ω τ y=leafSectionGram (E y) (F y) (b y) (Q y)) :
    b p^2*partial₂ 1 Q p=2*ω*r p*(partial₂ 1 r p*partial₂ 0 θ p-partial₂ 0 r p*partial₂ 1 θ p)-
      2*ω^2*r p*partial₂ 1 r p*Q p := by
  let A := fun y => ω*r y^2
  let C := fun y => b y^2
  let work := fun i y => A y*partial₂ i θ y+τ*partial₂ i h y
  have dA := ((hasDerivAt_pow 2 (r p)).comp_hasFDerivAt p dr.hasFDerivAt).const_mul ω
  have dC := (hasDerivAt_pow 2 (b p)).comp_hasFDerivAt p db.hasFDerivAt
  simp only [Function.comp_def] at dA dC
  have dc : DifferentiableAt ℝ C p := dC.differentiableAt
  have eA (i) : partial₂ i A p=2*ω*r p*partial₂ i r p := by
    change fderiv ℝ (fun y => ω*r y^2) p _=_
    rw [dA.fderiv];simp [partial₂];ring
  have derivWork (i j : Fin 2) : partial₂ i (work j) p=2*ω*r p*partial₂ i r p*partial₂ j θ p+
      A p*partial₂ i (partial₂ j θ) p+τ*partial₂ i (partial₂ j h) p := by
    have df:=((dA.differentiableAt.mul (partial_differentiable st j)).hasFDerivAt.add
      ((partial_differentiable sh j).hasFDerivAt.const_mul τ)).fderiv
    change fderiv ℝ (fun y => ω*r y^2*partial₂ j θ y+τ*partial₂ j h y) p _=_
    rw [df];change partial₂ i (fun y => A y*partial₂ j θ y) p + τ*partial₂ i (partial₂ j h) p=_
    rw [partial_product dA.differentiableAt (partial_differentiable st j),eA]
  have et : work 0 =ᶠ[𝓝 p] fun y => C y*Q y :=
    gram.mono fun _ e => (screw_section_readings e).2.2.2.1
  have ex : work 1 =ᶠ[𝓝 p] fun _ => 0 := gram.mono fun _ e => (screw_section_readings e).2.2.2.2.1
  have len : C =ᶠ[𝓝 p] fun y => ω^2*r y^2+τ^2 :=
    gram.mono fun _ e => (screw_section_readings e).2.2.2.2.2.symm
  have scale := partial_germ len 1
  have radial := ((((hasDerivAt_pow 2 (r p)).comp_hasFDerivAt p dr.hasFDerivAt).const_mul (ω^2)).add_const (τ^2)).fderiv
  simp only [Function.comp_def] at radial
  have dxC : partial₂ 1 C p=2*ω^2*r p*partial₂ 1 r p := by
    rw [scale];unfold partial₂;rw [radial];simp;ring
  have xw:=partial_germ et 1;have tw:=partial_germ ex 0
  rw [derivWork,partial_product dc dQ,dxC,mixed_partials st 1 0,mixed_partials sh 1 0] at xw
  rw [derivWork] at tw
  rw [show partial₂ 0 (fun _ : P => (0:ℝ)) p=0 by simp [partial₂]] at tw
  dsimp only [C] at xw
  linear_combination -xw+tw

/-- The signed Euclidean screw invariant is calibrated by the actual vertical
work. Squaring removes the orientation of the section; the volume factor E F b²
is retained even when the coordinates are not volume normalized. -/
theorem screw_section_twist_square {r θ h E F b Q : P → ℝ} {ω τ : ℝ} {p : P}
    (dr : DifferentiableAt ℝ r p) (st : ContDiffAt ℝ 2 θ p) (sh : ContDiffAt ℝ 2 h p)
    (db : DifferentiableAt ℝ b p) (dQ : DifferentiableAt ℝ Q p)
    (gram : ∀ᶠ y in 𝓝 p,screwSectionGram r θ h ω τ y=leafSectionGram (E y) (F y) (b y) (Q y)) :
    (b p^4*partial₂ 1 Q p)^2=(2*ω*τ)^2*(E p*F p*b p^2) := by
  have curl:=screw_section_work_curl dr st sh db dQ gram
  obtain ⟨_,_,_,work,off,length⟩:=screw_section_readings gram.self_of_nhds
  dsimp only at work off
  let J := r p*(partial₂ 0 r p*(partial₂ 1 θ p*τ-ω*partial₂ 1 h p)-
    partial₂ 1 r p*(partial₂ 0 θ p*τ-ω*partial₂ 0 h p))
  have sign : b p^4*partial₂ 1 Q p=-(2*ω*τ)*J := by
    dsimp only [J]
    linear_combination (b p)^2*curl+2*ω^2*r p*(partial₂ 1 r p)*work -
      2*ω^2*r p*(partial₂ 0 r p)*off+
      2*ω*r p*(partial₂ 0 r p*partial₂ 1 θ p-partial₂ 1 r p*partial₂ 0 θ p)*length
  have vol : J^2=E p*F p*b p^2:=screw_section_volume gram.self_of_nhds
  rw [sign,←vol];ring

/-- In a genuine off-axis cylindrical measurement the actual full Gram data
and enclosed volume give the screw Hessian with its coefficient b⁴Qₓ.
Neither a quotient Hessian law nor an independent pitch calibration is assumed. -/
theorem section_measured_orbit_hessian {r θ h E F b Q : P → ℝ} {ω τ : ℝ} {p : P}
    (sr : ContDiffAt ℝ 2 r p) (st : ContDiffAt ℝ 2 θ p) (sh : ContDiffAt ℝ 2 h p)
    (db : DifferentiableAt ℝ b p) (dQ : DifferentiableAt ℝ Q p) (ho : ω≠0)
    (rp : 0<r p) (bp : 0<b p) (ep : E p≠0) (fp : F p≠0) (volume : E p*F p*b p^2=1)
    (gram : ∀ᶠ y in 𝓝 p,screwSectionGram r θ h ω τ y=leafSectionGram (E y) (F y) (b y) (Q y)) :
    orthogonalOrbitHessian E F b p ((b p^4*partial₂ 1 Q p)^2/(4*b p^3)) := by
  have rate:=screw_section_twist_square (sr.differentiableAt (by norm_num)) st sh db dQ gram
  rw [volume,mul_one] at rate
  rw [rate]
  let η:=fun y => h y-(τ/ω)*θ y
  have sm : ContDiffAt ℝ 2 η p:=sh.sub (contDiffAt_const.mul st)
  have gs := gram.and ((sr.continuousAt.eventually (lt_mem_nhds rp)).and
    ((st.eventually (by norm_num)).and (sh.eventually (by norm_num))))
  have hor := gs.mono fun y e => screw_section_horizontal_gram ho e.2.1
    (e.2.2.1.differentiableAt (by norm_num)) (e.2.2.2.differentiableAt (by norm_num)) e.1
  apply measured_screw_hessian (η:=η) sr sm ho rp ep fp (hor.mono fun _ v => v.1)
    (hor.mono fun _ v => v.2.1) (hor.mono fun _ v => v.2.2)
  filter_upwards [gram,db.continuousAt.eventually (lt_mem_nhds bp)] with y e pos
  change Real.sqrt (ω^2*r y^2+τ^2)=b y
  rw [(screw_section_readings e).2.2.2.2.2,Real.sqrt_sq pos.le]

end
end Ericksen.OneTwist
