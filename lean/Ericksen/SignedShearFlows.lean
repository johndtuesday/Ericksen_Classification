import Ericksen.PhysicalSeparatedGauss
namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Differentiating the absolute shear root at a nonzero reading retains
the local orientation, including on the negative branch. -/
theorem shear_root_derivative {F : ℝ → ℝ} {x v : ℝ} (d : HasDerivAt F v x) (nz : F x≠0) :
    HasDerivAt (fun t=>shearRoot (F t)) (shearOrientation (F x)*v/(2*shearRoot (F x))) x := by
  have h : HasDerivAt (fun t=>|F t|) (shearOrientation (F x)*v) x := by
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [show shearOrientation (F x)= -1 by simp [shearOrientation,not_lt.mpr neg.le],neg_one_mul]
      exact d.neg.congr_of_eventuallyEq ((d.continuousAt.eventually_lt continuousAt_const neg).mono fun _ e=>abs_of_neg e)
    · rw [show shearOrientation (F x)=1 by simp [shearOrientation,pos],one_mul]
      exact d.congr_of_eventuallyEq ((continuousAt_const.eventually_lt d.continuousAt pos).mono fun _ e=>abs_of_pos e)
  exact h.sqrt (abs_ne_zero.mpr nz)

/-- The differential of a shear root equals half its sign times the
opposite shift root times its normalized spatial reading. -/
theorem normalized_root_flow {F : ℝ → ℝ} {x v q A ε : ℝ} (d : HasDerivAt F v x)
    (nz : F x≠0) (qn : q≠0) (signF : shearOrientation (F x)=ε)
    (rate : v/shearRoot (F x*q)=A) :
    HasDerivAt (fun t=>shearRoot (F t)) (ε/2*shearRoot q*A) x := by
  have h:=shear_root_derivative d nz
  have prod : shearRoot (F x*q)=shearRoot (F x)*shearRoot q:=by unfold shearRoot;rw [abs_mul,Real.sqrt_mul (abs_nonneg _)]
  rw [prod] at rate
  rw [←rate,←signF]
  convert h using 1
  field_simp [(signed_shear_root nz).1.ne',(signed_shear_root qn).1.ne'];ring

/-- A positive fourth power in a physical ruler leaves the orientation
of the shift unchanged. -/
theorem cross_weight_orientation (a P : V → ℝ) (i : Fin 3) (m : V) :
    shearOrientation (crossWeight a P i m)=shearOrientation (pd i P m) := by
  unfold crossWeight shearOrientation
  simp only [mul_pos_iff_of_pos_left (pow_pos (Real.exp_pos _) 4)]

/-- The four first-order equations above (D.3), together with the
nonzero square roots and affine factors and the positive shear amplitudes. -/
def shearFlowSystem (f z T g w W : ℝ → ℝ) (cx cy r : ℝ) : Prop :=
  (∀ x∈Ioo (-r) r,0<f x ∧ z x≠0 ∧ T x≠0 ∧ HasDerivAt f (z x*T x) x ∧ HasDerivAt T (cx*z x^2) x) ∧
  (∀ y∈Ioo (-r) r,0<g y ∧ w y≠0 ∧ W y≠0 ∧ HasDerivAt g (w y*W y) y ∧ HasDerivAt W (cy*w y^2) y)

/-- The physical weights and shifts supply f'=zT, T'=cₓz², g'=wW,
and W'=cᵧw² everywhere on the same square as (D.3). In particular the
positive shear amplitudes have nonzero derivatives there. -/
theorem measured_shear_flows {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ}
    (d31 : d₃≠d₁) (d32 : d₃≠d₂) (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) :
    let f:=crossWeight (fun t=> -u t-v t) P 2
    let g:=crossWeight v Q 1
    let a:=d₃-d₁
    let b:=d₃-d₂
    let ε:=shearOrientation (pd 2 P s)
    let η:=shearOrientation (pd 1 Q s)
    let T:=fun x=>b₀+b₁*Q (leafRectangleMap s (x,0))
    let W:=fun y=>a₁-b₁*P (leafRectangleMap s (0,y))
    shearFlowSystem (xShearRoot s f) (signedShiftX s P Q) T (yShearRoot s g) (signedShiftY s P Q a b) W
      (4*η*b₁) (-4*ε*b^2*b₁/a^2) r := by
  intro f g a b ε η T W
  have an : a≠0:=sub_ne_zero.mpr d31
  have bn : b≠0:=sub_ne_zero.mpr d32
  have hz : 0∈Ioo (-r) r:=⟨neg_lt_zero.mpr square.radius,square.radius⟩
  have center : leafRectangleMap s (0,0)=s:=by simp [leafRectangleMap]
  have origin:=square.onSquare 0 hz 0 hz
  have es : ε^2=1:=(signed_shear_root (center ▸ origin.2.2.2.1)).2.2.1
  have ns : η^2=1:=(signed_shear_root (center ▸ origin.2.2.2.2.1)).2.2.1
  have en : ε≠0:=by intro h;simp [h] at es
  have nn : η≠0:=by intro h;simp [h] at ns
  constructor
  · intro x hx
    let m:=leafRectangleMap s (x,0)
    have h:=square.onSquare x hx 0 hz
    have reg:=h.2.2.1
    have px:=h.2.2.2.1
    have qx:=h.2.2.2.2.1
    have fn : f m≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) px
    have rate:=h.2.2.2.2.2.2.2.1.2.1
    change pd 1 f m/shearRoot (f m*pd 1 Q m)=T x at rate
    have fd:=(rectangle_reading_derivatives (reg.firstAxis.1.differentiableAt (by decide))).1
    have flow:=normalized_root_flow fd fn qx ((cross_weight_orientation _ _ _ _).trans reg.firstSign) rate
    have qd:=(rectangle_reading_derivatives (reg.firstAxis.2.1.differentiableAt (by decide))).1
    have tn : T x≠0:=rate ▸ div_ne_zero h.2.2.2.2.2.1 (signed_shear_root (mul_ne_zero fn qx)).1.ne'
    have qr:=signed_shear_root qx
    have signed : pd 1 Q m=η*shearRoot (pd 1 Q m)^2:=qr.2.2.2.trans (by rw [reg.secondSign])
    refine ⟨(signed_shear_root fn).1,mul_ne_zero (div_ne_zero en two_ne_zero) qr.1.ne',tn,flow,?_⟩
    convert (qd.const_mul b₁).const_add b₀ using 1
    change 4*η*b₁*(ε/2*shearRoot (pd 1 Q m))^2=b₁*pd 1 Q m
    calc
      _ = b₁*(η*shearRoot (pd 1 Q m)^2) := by ring_nf;rw [es];ring
      _ = _ := congrArg (b₁*·) signed.symm
  · intro y hy
    let m:=leafRectangleMap s (0,y)
    have h:=square.onSquare 0 hz y hy
    have reg:=h.2.2.1
    have py:=h.2.2.2.1
    have qy:=h.2.2.2.2.1
    have gn : g m≠0:=mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) qy
    have rate:=h.2.2.2.2.2.2.2.1.2.2.2
    change pd 2 g m/shearRoot (g m*pd 2 P m)=a/b*W y at rate
    have gd:=(rectangle_reading_derivatives (reg.secondAxis.1.differentiableAt (by decide))).2
    have flow:=normalized_root_flow gd gn py ((cross_weight_orientation _ _ _ _).trans reg.secondSign) rate
    have wn : W y≠0:=by
      intro zero;rw [zero,mul_zero] at rate
      exact div_ne_zero h.2.2.2.2.2.2.1 (signed_shear_root (mul_ne_zero gn py)).1.ne' rate
    have pd':=(rectangle_reading_derivatives (reg.secondAxis.2.1.differentiableAt (by decide))).2
    have pr:=signed_shear_root py
    have signed : pd 2 P m=ε*shearRoot (pd 2 P m)^2:=pr.2.2.2.trans (by rw [reg.firstSign])
    refine ⟨(signed_shear_root gn).1,mul_ne_zero (div_ne_zero (mul_ne_zero nn an) (mul_ne_zero two_ne_zero bn)) pr.1.ne',wn,?_,?_⟩
    · convert flow using 1
      change η*a/(2*b)*shearRoot (pd 2 P m)*W y=η/2*shearRoot (pd 2 P m)*(a/b*W y)
      ring
    · convert (pd'.const_mul b₁).const_sub a₁ using 1
      change -4*ε*b^2*b₁/a^2*(η*a/(2*b)*shearRoot (pd 2 P m))^2= -(b₁*pd 2 P m)
      calc
        _ = -(b₁*(ε*shearRoot (pd 2 P m)^2)) := by
          field_simp [an,bn];ring_nf;rw [ns];ring
        _ = _ := by rw [←signed]
end
end Ericksen.OneTwist
