import Ericksen.BlockStress

namespace Ericksen.Local.F3
noncomputable section
open Set Filter Topology Matrix BlockStress

private def strain (R r A k δ a b : ℝ) : Block :=
  ⟨(A*R/r)^2, (r*k/R)^2+(r*δ)^2, (r*k/R)*(a/R)+(r*δ)*b,(a/R)^2+b^2⟩

private lemma strain_mat (R r A k δ a b : ℝ) :
    Ericksen.f3Matrix R r A k δ a b * (Ericksen.f3Matrix R r A k δ a b).transpose =
      (strain R r A k δ a b).mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ericksen.f3Matrix, Block.mat, strain, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def strainAt (A C k δ a b u : ℝ) :=
  strain (Real.sqrt ((u-C)/A)) (Real.sqrt u) A k δ a b

private lemma strain_at_param (A C k δ a b : ℝ) (q : V) (hA : A ≠ 0)
    (hR : 0 < q 0) (hv : 0 < A*(q 0)^2+C) :
    strainAt A C k δ a b (radiusSq (current A C k δ a b q)) =
    strain (q 0) (Real.sqrt (A*(q 0)^2+C)) A k δ a b := by
  simp [strainAt, current, radius_cyl, Real.sq_sqrt hv.le,
    mul_div_cancel_left₀ _ hA, Real.sqrt_sq hR.le]

private lemma spatial_in_frames (c : Chart) (g h : Motion) (A C k δ a b : ℝ) (q : V) (hA : A ≠ 0)
    (hx : g.act (source q) ∈ c.source) (hR : 0 < q 0) (hv : 0 < A*(q 0)^2+C)
    (agree : (fun t => (c.place ⟨g.act (source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ current A C k δ a b) :
    spatialB c (h.act (current A C k δ a b q)) = conjugate h.Q
      (rotated (k*q 1+δ*q 2) (strainAt A C k δ a b (radiusSq (current A C k δ a b q))).mat) := by
  have image : c.place ⟨g.act (source q)⟩ = ⟨h.act (current A C k δ a b q)⟩ :=
    congrArg Current.mk agree.eq_of_nhds
  unfold spatialB
  rw [← image, c.leftInv _ hx, chartGradientInFrames _ _ _ _ _ _ _ _ _ _ hx hR hv agree,
    gram_right _ _ g.orthogonal, gram_right _ _ (rotation_transpose_mul _), gram_left,
    gram_left, strain_mat, strain_at_param _ _ _ _ _ _ _ hA hR hv]
  rfl

private lemma strain_diff (A C k δ a b u : ℝ) (hu : 0 < u) (hR : 0 < (u-C)/A) :
    SmoothBlockAt (strainAt A C k δ a b) u := by
  have r : DifferentiableAt ℝ Real.sqrt u := (Real.hasDerivAt_sqrt hu.ne').differentiableAt
  have R := ((differentiableAt_id (𝕜 := ℝ) (x := u)).sub_const C).div_const A
  have R' := (Real.hasDerivAt_sqrt hR.ne').differentiableAt.comp u R
  have rne := (Real.sqrt_pos.mpr hu).ne'
  have Rne := (Real.sqrt_pos.mpr hR).ne'
  let f := fun x : ℝ => Real.sqrt ((x-C)/A)
  have h1 : DifferentiableAt ℝ (fun x => A * f x / Real.sqrt x) u := (R'.const_mul A).div r rne
  have h2 : DifferentiableAt ℝ (fun x => Real.sqrt x * k / f x) u := (r.mul_const k).div R' Rne
  have h3 := r.mul_const δ
  have h4 : DifferentiableAt ℝ (fun x => a / f x) u := (differentiableAt_const _).div R' Rne
  exact ⟨h1.pow 2, (h2.pow 2).add (h3.pow 2), (h2.mul h4).add (h3.mul_const b),
    (h4.pow 2).add_const (b^2)⟩

/-- F3 sufficiency in the two fixed rigid frames of Table 11 at a regular
parameter base. Orthogonal matrices of either sign are allowed. -/
theorem incompressible_of_regular_chart (c : Chart) (g h : Motion) (A C k δ a b : ℝ)
    (volume : A*(k*b-δ*a)=1) (q : V)
    (base : c.base.coords = g.act ((Family.cylinderCylinder A C k δ a b volume).source q))
    (regular : (Family.cylinderCylinder A C k δ a b volume).regular q)
    (agree : let row := Family.cylinderCylinder A C k δ a b volume
      (fun t => (c.place ⟨g.act (row.source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ row.current) :
    incompressible c := by
  change c.base.coords = g.act (source q) at base
  change 0 < q 0 ∧ 0 < A*(q 0)^2+C at regular
  change (fun t => (c.place ⟨g.act (source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ current A C k δ a b at agree
  let f := fun x : V => (c.place ⟨x⟩).coords
  let Y := current A C k δ a b
  let B := strainAt A C k δ a b
  let x₀ := Y q
  let y₀ := (c.place c.base).coords
  let u₀ := radiusSq x₀
  have bx : g.act (source q) ∈ c.source := base ▸ c.hasBase
  have ybase : h.act x₀ = y₀ := agree.eq_of_nhds.symm.trans (congrArg f base.symm)
  have xbase : h.undo y₀ = x₀ := by rw [← ybase, h.undo_act]
  have src : map (g.act ∘ source) (𝓝 q) = 𝓝 (g.act (source q)) := by
    rw [← Filter.map_map, source_map_nhds q regular.1, g.map_act]
  have tgt : map (h.act ∘ Y) (𝓝 q) = 𝓝 y₀ := calc
    _ = map (f ∘ (g.act ∘ source)) (𝓝 q) := map_congr agree.symm
    _ = map f (map (g.act ∘ source) (𝓝 q)) := map_map.symm
    _ = _ := by rw [src, place_map_nhds _ bx, ← base]
  have hA : A ≠ 0 := by intro hz; simp [hz] at volume
  have cont0 : Continuous (fun t : V => t 0) := continuous_apply 0
  have contV : Continuous (fun t : V => A*(t 0)^2+C) := (continuous_const.mul (cont0.pow 2)).add continuous_const
  have hs : ∀ᶠ t in 𝓝 q, g.act (source t) ∈ c.source :=
    eventually_map.mp (show ∀ᶠ x in map (g.act ∘ source) (𝓝 q), x ∈ c.source by
      rw [src]; exact c.openSource.mem_nhds bx)
  have good := ((cont0.continuousAt.eventually (lt_mem_nhds regular.1)).and
    (contV.continuousAt.eventually (lt_mem_nhds regular.2))).and
    (hs.and (eventually_eventually_nhds.mpr agree))
  have hB : ∀ᶠ t in 𝓝 q, spatialB c (h.act (Y t)) =
      conjugate h.Q (rotated (k*t 1+δ*t 2) (B (radiusSq (Y t))).mat) := by
    filter_upwards [good] with t ht
    exact spatial_in_frames _ _ _ _ _ _ _ _ _ _ hA ht.2.1 ht.1.1 ht.1.2 ht.2.2
  have dets : ∀ᶠ t in 𝓝 q, jacobian c ⟨g.act (source t)⟩ = h.Q.det*g.Q.det := by
    filter_upwards [good] with t ht
    unfold jacobian
    rw [chartGradientInFrames _ _ _ _ _ _ _ _ _ _ ht.2.1 ht.1.1 ht.1.2 ht.2.2]
    simp only [det_mul, det_transpose, rotation_det,
      Ericksen.f3Isochoric _ _ _ _ _ _ _ ht.1.1 (Real.sqrt_pos.mpr ht.1.2) volume, one_mul, mul_one]
  have sign : h.Q.det*g.Q.det = 1 := by
    have pos : 0 < h.Q.det*g.Q.det := (mem_of_mem_nhds dets) ▸ c.oriented _ bx
    have sq : (h.Q.det*g.Q.det)^2 = 1 := calc
      _ = (h.Q.det*h.Q.det)*(g.Q.det*g.Q.det) := by ring
      _ = 1 := by rw [det_square _ h.orthogonal, det_square _ g.orthogonal, one_mul]
    nlinarith
  constructor
  · apply near_of_eventually c.openSource c.hasBase
    rw [base, ← src, eventually_map]
    exact dets.mono fun _ ht => ht.trans sign
  intro Ω W hΩ hmem hW
  have trace : ∀ᶠ y in 𝓝 y₀, tracePair (spatialB c y) = (B (radiusSq (h.undo y))).pair := by
    rw [← tgt, eventually_map]
    filter_upwards [hB] with t ht
    simp only [Function.comp_apply, ht, pair_conj _ _ h.orthogonal, pair_rotated, h.undo_act]
  have ueq : u₀ = A*(q 0)^2+C := by
    unfold u₀ x₀ Y current
    rw [radius_cyl, Real.sq_sqrt regular.2.le]
  have pos : 0 < u₀ := ueq ▸ regular.2
  have srcPos : 0 < (u₀-C)/A := by
    rw [ueq, add_sub_cancel_right, mul_div_cancel_left₀ _ hA]
    exact pow_pos regular.1 2
  have nearPos : ∀ᶠ u in 𝓝 u₀, 0 < u ∧ 0 < (u-C)/A :=
    (lt_mem_nhds pos).and (((continuous_id.sub continuous_const).div_const A).continuousAt.eventually
      (lt_mem_nhds srcPos))
  have domain : (B u₀).pair ∈ Ω := by
    change tracePair (spatialB c y₀) ∈ Ω at hmem
    rwa [mem_of_mem_nhds trace, xbase] at hmem
  have hDom : ∀ᶠ u in 𝓝 u₀, (B u).pair ∈ Ω :=
    (pair_diff (strain_diff _ _ _ _ _ _ _ pos srcPos)).continuousAt (hΩ.mem_nhds domain)
  let v := fun u => (B u).stress W
  let t := fun u => (v u).tt
  let d := fun u => ((v u).rr-(v u).tt)/u
  let s := fun u => (v u).tz/Real.sqrt u
  let z := fun u => (v u).zz
  let T := cylindricalStress t d s z
  have tensor : elastic c W =ᶠ[𝓝 y₀] h.pushStress T := by
    change ∀ᶠ y in 𝓝 y₀, _
    rw [← tgt, eventually_map]
    filter_upwards [hB,good] with t ht hg
    simp only [Function.comp_apply, Motion.pushStress, h.undo_act, stress_in_frames c W h ht]
    apply congrArg (conjugate h.Q)
    change rotated _ (v (radiusSq (cyl _ _ _))).mat = _
    rw [radius_cyl]
    exact rotated_tensor v _ _ _ (Real.sqrt_pos.mpr hg.1.2)
  have profiles : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ t u ∧ DifferentiableAt ℝ d u ∧
      DifferentiableAt ℝ s u ∧ DifferentiableAt ℝ z u := by
    filter_upwards [hDom,nearPos] with u hu hpos
    obtain ⟨hr,ht,hs,hz⟩ := stress_diff (strain_diff _ _ _ _ _ _ _ hpos.1 hpos.2)
      (hW.contDiffAt (hΩ.mem_nhds hu))
    exact ⟨ht,(hr.sub ht).div differentiableAt_id hpos.1.ne',
      hs.div (Real.hasDerivAt_sqrt hpos.1.ne').differentiableAt (Real.sqrt_pos.mpr hpos.1).ne',hz⟩
  obtain ⟨p,hp⟩ := cylindricalStress_pressure T x₀ t d s z Filter.EventuallyEq.rfl profiles
  have radCont : Continuous radiusSq := ((continuous_apply 0).mul (continuous_apply 0)).add
    ((continuous_apply 1).mul (continuous_apply 1))
  have dr : ∀ᶠ y in 𝓝 x₀, ∀ a, DifferentiableAt ℝ (fun q => T q a) y := by
    filter_upwards [radCont.continuousAt profiles] with y hy
    exact cylindricalStress_rows _ _ _ _ y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  have atBase : elastic c W =ᶠ[𝓝 (h.act x₀)] h.pushStress T := ybase.symm ▸ tensor
  have hp' := pressure_pushStress h T (elastic c W) x₀ atBase dr p hp
  rw [ybase] at hp'
  have hu : Tendsto (radiusSq ∘ h.undo) (𝓝 y₀) (𝓝 u₀) := by
    simpa only [u₀, Function.comp_apply, xbase] using (radCont.continuousAt.comp (h.undo_deriv y₀).continuousAt).tendsto
  refine ⟨p ∘ h.undo,near_of_eventually c.openTarget (c.mapsTo _ c.hasBase) ?_⟩
  filter_upwards [hp', trace, hu hDom] with y hy he hd
  exact ⟨he.symm ▸ hd,hy⟩

end
end Ericksen.Local.F3
