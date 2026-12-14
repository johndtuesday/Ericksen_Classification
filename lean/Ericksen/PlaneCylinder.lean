import Ericksen.ParametricEquilibrium

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix Cartesian BlockStress

namespace PlaneCylinder
private abbrev pr (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

def frame (a b c e : ℝ) : Mat := !![a,0,0;0,b,0;0,c,e]
def block (a b c e : ℝ) : Block := ⟨a^2,b^2,b*c,c^2+e^2⟩

private lemma frame_gram (a b c e : ℝ) :
    frame a b c e * (frame a b c e).transpose = (block a b c e).mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,block,Block.mat,mul_apply,Fin.sum_univ_three] <;> ring

private lemma frame_det (a b c e : ℝ) : (frame a b c e).det = a*b*e := by
  simp [frame, det_fin_three]

private lemma jac_id (x : V) : jac id x = 1 := by
  ext i j
  simp [jac, fderiv_id, basisVector, one_apply]

def radialTensor (v : ℝ → Block) : V → Mat :=
  cylindricalStress (fun u => (v u).tt) (fun u => ((v u).rr-(v u).tt)/u)
    (fun u => (v u).tz/Real.sqrt u) (fun u => (v u).zz)

/-- At positive radius a smooth radial block with only angle–axis shear has a
pressure germ and differentiable Cartesian rows. -/
theorem radialTensor_pressure (v : ℝ → Block) (x : V) (pos : 0 < radiusSq x)
    (dv : ∀ᶠ u in 𝓝 (radiusSq x), SmoothBlockAt v u) : HasPressure (radialTensor v) x := by
  have hf : ∀ᶠ u in 𝓝 (radiusSq x), DifferentiableAt ℝ (fun u => (v u).tt) u ∧
      DifferentiableAt ℝ (fun u => ((v u).rr-(v u).tt)/u) u ∧
      DifferentiableAt ℝ (fun u => (v u).tz/Real.sqrt u) u ∧
      DifferentiableAt ℝ (fun u => (v u).zz) u := by
    filter_upwards [dv,lt_mem_nhds pos] with u hd hp
    exact ⟨hd.2.1,(hd.1.sub hd.2.1).div differentiableAt_id hp.ne',
      hd.2.2.1.div (Real.hasDerivAt_sqrt hp.ne').differentiableAt (Real.sqrt_pos.mpr hp).ne',hd.2.2.2⟩
  constructor
  · have rc : Continuous radiusSq := ((continuous_apply 0).mul (continuous_apply 0)).add
      ((continuous_apply 1).mul (continuous_apply 1))
    filter_upwards [rc.continuousAt hf] with y hy
    exact cylindricalStress_rows _ _ _ _ y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
  · exact cylindricalStress_pressure _ x _ _ _ _ Filter.EventuallyEq.rfl hf

def toCylinder (α β γ d : ℝ) (t : V) :=
  cyl (Real.sqrt (2*α*t 0+d)) (β*t 1) (t 2/(α*β)+γ*t 1)

private def f1Block (α β γ u : ℝ) := block (α/Real.sqrt u) (Real.sqrt u*β) γ (1/(α*β))

private lemma f1_smooth (α β γ u : ℝ) (hu : 0 < u) : SmoothBlockAt (f1Block α β γ) u := by
  have r := (Real.hasDerivAt_sqrt hu.ne').differentiableAt
  have a := (differentiableAt_const α).div r (Real.sqrt_pos.mpr hu).ne'
  have b := r.mul_const β
  exact ⟨a.pow 2,b.pow 2,b.mul_const γ,differentiableAt_const _⟩

theorem toCylinder_jac (α β γ d : ℝ) (q : V) (pos : 0 < 2*α*q 0+d) :
    DifferentiableAt ℝ (toCylinder α β γ d) q ∧ jac (toCylinder α β γ d) q = F3.rotation (β*q 1) *
      frame (α/Real.sqrt (2*α*q 0+d)) (Real.sqrt (2*α*q 0+d)*β) γ (1/(α*β)) := by
  have rad : HasDerivAt (fun s : ℝ => Real.sqrt (2*α*s+d))
      (α/Real.sqrt (2*α*q 0+d)) (q 0) := by
    convert ((((hasDerivAt_id (q 0)).const_mul (2*α)).add_const d).sqrt pos.ne') using 1
    simp [id]
    ring
  have r := rad.comp_hasFDerivAt q (pr 0).hasFDerivAt
  have θ := (pr 1).hasFDerivAt (x := q) |>.const_mul β
  have z := (((hasDerivAt_id (q 2)).div_const (α*β)).comp_hasFDerivAt q (pr 2).hasFDerivAt).add ((pr 1).hasFDerivAt.const_mul γ)
  constructor
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact r.differentiableAt.mul θ.differentiableAt.cos
    · exact r.differentiableAt.mul θ.differentiableAt.sin
    · exact z.differentiableAt
  · unfold toCylinder
    refine (F3.cylJac _ _ _ q r θ z).trans ?_
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frame,pr,basisVector,div_eq_mul_inv]

/-- Regular F1 equilibrium for the exact parameter row and independent motions. -/
theorem f1_regular (c : Chart) (g h : Motion) (α β γ d : ℝ) (nz : α*β ≠ 0) (q : V)
    (base : c.base.coords = g.act q) (pos : 0 < 2*α*q 0+d)
    (agree : (fun t => (c.place ⟨g.act t⟩).coords) =ᶠ[𝓝 q] h.act ∘
      (Family.planeCylinder α β γ d nz).current) : incompressible c := by
  let Y := toCylinder α β γ d
  let r := fun t : V => Real.sqrt (2*α*t 0+d)
  let θ := fun t : V => β*t 1
  let J := fun t => F3.rotation (θ t) * frame (α/r t) (r t*β) γ (1/(α*β))
  have posNear : ∀ᶠ t : V in 𝓝 q, 0 < 2*α*t 0+d :=
    ((continuous_const.mul (continuous_apply 0)).add continuous_const).continuousAt (lt_mem_nhds pos)
  have ueq (t : V) (ht : 0 < 2*α*t 0+d) : radiusSq (Y t) = 2*α*t 0+d := by
    simp [Y,toCylinder,radius_cyl,Real.sq_sqrt ht.le]
  apply development_equilibrium c g h id Y q base agree (Filter.map_id)
    J θ radiusSq (f1Block α β γ) (model := radialTensor)
  · filter_upwards [posNear] with t ht
    obtain ⟨dy,hy⟩ := toCylinder_jac α β γ d t ht
    have hr : r t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    refine ⟨differentiableAt_id,dy,jac_id t ▸ isUnit_one,?_,?_,?_⟩
    · rw [jac_id,mul_one]; exact hy.symm
    · simp only [J,det_mul,F3.rotation_det,one_mul,frame_det]
      field_simp [hr,nz]
      ring
    · rw [gram_left,frame_gram,ueq t ht]
      rfl
  · exact (((continuous_apply 0).mul (continuous_apply 0)).add
      ((continuous_apply 1).mul (continuous_apply 1))).continuousAt
  · rw [ueq q pos]
    exact (lt_mem_nhds pos).mono fun u hu => f1_smooth _ _ _ u hu
  · intro v
    filter_upwards [posNear] with t ht
    change rotated _ (v (radiusSq (cyl _ _ _))).mat = _
    rw [radius_cyl]
    exact rotated_tensor _ _ _ _ (Real.sqrt_pos.mpr ht)
  · exact fun v dv => radialTensor_pressure v _ ((ueq q pos).symm ▸ pos) dv


/-- In the fixed Cartesian frame a block depending on the first coordinate
has pressure equal to its first diagonal entry. -/
theorem planarTensor_pressure (v : ℝ → Block) (x : V)
    (dv : ∀ᶠ s in 𝓝 (x 0), SmoothBlockAt v s) :
    HasPressure (fun y => (v (y 0)).mat) x := by
  have nearD := (pr 0).continuous.continuousAt dv
  constructor
  · filter_upwards [nearD] with y hd
    obtain ⟨a,b,c,e⟩ := hd
    have proj := (pr 0).differentiableAt (x := y)
    intro i
    apply differentiableAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      first | exact a.comp y proj | exact b.comp y proj | exact c.comp y proj |
        exact e.comp y proj | exact differentiableAt_const _
  · refine ⟨fun y => (v (y 0)).rr,?_⟩
    filter_upwards [nearD] with y hd
    obtain ⟨a,b,c,e⟩ := hd
    have hd0 (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f (y 0)) :
        fderiv ℝ (fun t : V => f (t 0)) y = deriv f (y 0) • pr 0 :=
      (hf.hasDerivAt.comp_hasFDerivAt y (pr 0).hasFDerivAt).fderiv
    refine ⟨a.comp y (pr 0).differentiableAt,fun i => ?_⟩
    fin_cases i <;>
      simp [divergence,Block.mat,Fin.sum_univ_three,hd0 _ a,hd0 _ b,hd0 _ c,hd0 _ e,pr,basisVector]

def toPlane (α β γ : ℝ) (t : V) : V := ![α*(t 0)^2/2, β*t 1, t 2/(α*β)+γ*t 1]
private def f2Block (α β γ s : ℝ) :=
  let r := Real.sqrt (2*s/α)
  block (α*r) (β/r) (γ/r) (1/(α*β))

private lemma f2_smooth (α β γ s : ℝ) (hu : 0 < 2*s/α) : SmoothBlockAt (f2Block α β γ) s := by
  have arg := ((differentiableAt_id (𝕜 := ℝ) (x := s)).const_mul 2).div_const α
  have r := (Real.hasDerivAt_sqrt hu.ne').differentiableAt.comp s arg
  have ne := (Real.sqrt_pos.mpr hu).ne'
  have a := r.const_mul α
  have b := (differentiableAt_const β).div r ne
  have c := (differentiableAt_const γ).div r ne
  exact ⟨a.pow 2,b.pow 2,b.mul c,(c.pow 2).add_const _⟩

theorem toPlane_jac (α β γ : ℝ) (q : V) (pos : 0 < q 0) :
    DifferentiableAt ℝ (toPlane α β γ) q ∧ jac (toPlane α β γ) q =
      frame (α*q 0) (β/q 0) (γ/q 0) (1/(α*β)) * F3.scaleColumns (q 0) := by
  have da : HasDerivAt (fun s : ℝ => α*s^2/2) (α*q 0) (q 0) := by
    convert (((hasDerivAt_pow 2 (q 0)).const_mul α).div_const 2) using 1
    ring
  have a := da.comp_hasFDerivAt q (pr 0).hasFDerivAt
  have b := ((pr 1).hasFDerivAt (x := q)).const_mul β
  have e := (((hasDerivAt_id (q 2)).div_const (α*β)).comp_hasFDerivAt q (pr 2).hasFDerivAt).add
    ((pr 1).hasFDerivAt.const_mul γ)
  have H : HasFDerivAt (toPlane α β γ)
      (ContinuousLinearMap.pi (![_,_,_] : Fin 3 → (V →L[ℝ] ℝ))) q :=
    hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact a; exact b; exact e)
  refine ⟨H.differentiableAt,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jac,H.fderiv,frame,F3.scaleColumns,mul_apply,Fin.sum_univ_three,pr,basisVector,pos.ne']

private lemma zero_rotation : F3.rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F3.rotation,one_apply]

/-- Regular F2 equilibrium for the cylinder-to-plane development. -/
theorem f2_regular (c : Chart) (g h : Motion) (α β γ : ℝ) (nz : α*β ≠ 0) (q : V)
    (base : c.base.coords = g.act (F3.source q)) (pos : 0 < q 0)
    (agree : (fun t => (c.place ⟨g.act (F3.source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘
      (Family.cylinderPlane α β γ nz).current) : incompressible c := by
  let Y := toPlane α β γ
  let L := fun t : V => frame (α*t 0) (β/t 0) (γ/t 0) (1/(α*β))
  let J := fun t : V => L t * (F3.rotation (t 1)).transpose
  have posNear : ∀ᶠ t : V in 𝓝 q, 0 < t 0 := (continuous_apply 0).continuousAt (lt_mem_nhds pos)
  have ha := left_ne_zero_of_mul nz
  have ueq (t : V) : 2*(Y t 0)/α = (t 0)^2 := by
    change 2*(α*(t 0)^2/2)/α = _
    field_simp [ha]
  apply development_equilibrium c g h F3.source Y q base agree (F3.source_map_nhds _ pos)
    J (fun _ => 0) (fun x => x 0) (f2Block α β γ) (model := fun v y => (v (y 0)).mat)
  · filter_upwards [posNear] with t ht
    obtain ⟨dy,hy⟩ := toPlane_jac α β γ t ht
    refine ⟨(F3.source_smooth _).differentiableAt le_rfl,dy,?_,?_,?_,?_⟩
    · apply (jac F3.source t).isUnit_iff_isUnit_det.mpr
      rw [F3.source_jac,det_mul,F3.rotation_det,one_mul]
      simp [F3.scaleColumns,det_fin_three,ht.ne']
    · rw [F3.source_jac,hy]
      change L t * _ * (_ * _) = _
      rw [← Matrix.mul_assoc _ (F3.rotation _) (F3.scaleColumns _),
        Matrix.mul_assoc (L t),F3.rotation_transpose_mul,mul_one]
    · simp only [J,L,det_mul,det_transpose,F3.rotation_det,mul_one,frame_det]
      field_simp [ht.ne',nz]
      ring
    · rw [gram_right _ _ (F3.rotation_transpose_mul _),frame_gram]
      simp [rotated,zero_rotation,f2Block,ueq,Real.sqrt_sq ht.le]
  · exact (continuous_apply 0).continuousAt
  · have hp : 0 < 2*(Y q 0)/α := (ueq q).symm ▸ pow_pos pos 2
    have cont : Continuous (fun s : ℝ => 2*s/α) := (continuous_const.mul continuous_id).div_const α
    filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hp)] with s hs
    exact f2_smooth _ _ _ s hs
  · intro v
    simp [rotated,zero_rotation]
  · exact fun v hv => planarTensor_pressure v _ hv

end PlaneCylinder

/-- Full F1 sufficiency, including smooth Cartesian extensions of the listed row. -/
theorem incompressible_of_listed_F1 (c : Chart) (α β γ d : ℝ) (nz : α*β ≠ 0)
    (w : listedFamily c (.planeCylinder α β γ d nz)) : incompressible c :=
  incompressible_of_listed_regular (.planeCylinder α β γ d nz) (fun _ _ => Filter.map_id)
    (fun c g h q => PlaneCylinder.f1_regular c g h α β γ d nz q) c w

/-- Full F2 sufficiency for the original cylinder-to-plane listing. -/
theorem incompressible_of_listed_F2 (c : Chart) (α β γ : ℝ) (nz : α*β ≠ 0)
    (w : listedFamily c (.cylinderPlane α β γ nz)) : incompressible c :=
  incompressible_of_listed_regular (.cylinderPlane α β γ nz) F3.source_map_nhds
    (fun c g h q => PlaneCylinder.f2_regular c g h α β γ nz q) c w

end
end Ericksen.Local
