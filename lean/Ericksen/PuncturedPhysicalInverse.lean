import Ericksen.ConullOrbitTransfer

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes MeasureTheory

/-- Physical hypotheses on a single global placement: bijectivity between
the complements of the two centers, Cartesian C², unit determinant, and
pointwise matching of the two unit-rate similarity velocities. -/
def puncturedVolumePlacement (F : V→V) (Y D : Generator 1) (q p : V) : Prop :=
  BijOn F {x | x≠q} {y | y≠p} ∧
  ∀ x,x≠q → ContDiffAt ℝ 2 F x ∧ (chartJac F x).det=1 ∧ fderiv ℝ F x (Y.field x)=D.field (F x)

/-- The inverse selected from the actual punctured Cartesian source.
Its value at the missing target center is immaterial. -/
def puncturedPlacementInverse (F : V→V) (q : V) := Function.invFunOn F {x | x≠q}

/-- The selected inverse maps punctured spaces into one another and
inverts the placement in both directions away from the centers. -/
theorem punctured_inverse_values (F : V→V) (q p : V) (bij : BijOn F {x | x≠q} {y | y≠p}) :
    let G:=puncturedPlacementInverse F q
    (∀ x,x≠q → F x≠p ∧ G (F x)=x) ∧ (∀ y,y≠p → G y≠q ∧ F (G y)=y) := by
  intro G;exact ⟨fun _ hx=>⟨bij.mapsTo hx,bij.invOn_invFunOn.1 hx⟩,
    fun _ hy=>⟨bij.surjOn.mapsTo_invFunOn hy,bij.invOn_invFunOn.2 hy⟩⟩

/-- A continuous local inverse supplied by the Cartesian inverse function theorem
gives a branch agreeing with the set-theoretic inverse on a neighborhood. This
deduces inverse C² from forward C² and unit determinant at the preimage. -/
theorem selected_inverse_smooth (F : V→V) (q p y : V) (bij : BijOn F {x | x≠q} {v | v≠p}) (away : y≠p) :
    let G:=puncturedPlacementInverse F q;let x:=G y
    ContDiffAt ℝ 2 F x → (chartJac F x).det=1 → ContDiffAt ℝ 2 G y := by
  intro G x reg vol
  obtain ⟨left,right⟩:=punctured_inverse_values F q p bij
  have nz : x≠q:=(right y away).1
  have fx : F x=y:=(right y away).2
  have unit : (jac F x).det=1:=chartJac_eq (reg.differentiableAt (by decide)) ▸ vol
  obtain ⟨e,eq,mem,sm⟩:=regular_parameters reg (unit.trans_ne one_ne_zero)
  rw [fx] at sm
  have target : y∈e.target:=by rw [←fx,←eq];exact e.map_source mem
  have base : e.symm y=x:=by rw [←fx,←eq];exact e.left_inv mem
  have near : ∀ᶠ z in 𝓝 y,e.symm z≠q:=sm.continuousAt (eventually_ne_nhds (base ▸ nz))
  apply sm.congr_of_eventuallyEq
  filter_upwards [near,e.open_target.mem_nhds target] with z hz ht
  have pair : F (e.symm z)=z:=eq ▸ e.right_inv ht
  simpa only [pair] using (left _ hz).2

/-- The derivative of the selected inverse carries the target similarity
back to the source, with determinant one. Only forward physical data and
punctured-space bijectivity enter. -/
theorem punctured_inverse_calculus (F : V→V) (Y D : Generator 1) (q p : V) (data : puncturedVolumePlacement F Y D q p) :
    let G:=puncturedPlacementInverse F q
    puncturedMatched F Y D q p ∧ puncturedMatched G D Y p q ∧ ∀ y,y≠p → (chartJac G y).det=1 := by
  intro G
  obtain ⟨bij,pt⟩:=data
  obtain ⟨left,right⟩:=punctured_inverse_values F q p bij
  have calcAt (y : V) (nz : y≠p) :
      (G y≠q ∧ ContDiffAt ℝ 2 G y ∧ fderiv ℝ G y (D.field y)=Y.field (G y)) ∧ (chartJac G y).det=1:=by
    let x:=G y
    obtain ⟨nx,fx⟩:=right y nz
    obtain ⟨rf,vol,matchF⟩:=pt x nx
    have rg : ContDiffAt ℝ 2 G y:=selected_inverse_smooth F q p y bij nz rf vol
    have dg :=rg.differentiableAt (by decide)
    have df :=rf.differentiableAt (by decide)
    have inv : G ∘ F =ᶠ[𝓝 x] id:=(eventually_ne_nhds nx).mono fun z hz=>(left z hz).2
    have back:=inv.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp x (fx.symm ▸ dg) df,fderiv_id] at back
    have law:=DFunLike.congr_fun back (Y.field x)
    change fderiv ℝ G (F x) (fderiv ℝ F x (Y.field x))=Y.field x at law
    rw [matchF,fx] at law
    have v:=inverse_unit_volume F G x df (fx.symm ▸ dg) inv vol
    rw [fx,←chartJac_eq dg] at v
    exact ⟨⟨nx,rg,law⟩,v⟩
  exact ⟨fun x nx=>⟨(left x nx).1,(pt x nx).1,(pt x nx).2.2⟩,fun y ny=>(calcAt y ny).1,fun y ny=>(calcAt y ny).2⟩

/-- Log radius is C² at every noncentral physical point. -/
theorem centered_log_radius_smooth (q x : V) (away : x≠q) : ContDiffAt ℝ 2 (centeredLogRadius q) x := by
  let f:=fun y : V=>dot (y-q) (y-q)
  have sm : ContDiffAt ℝ 2 f x:=by
    apply ContDiffAt.sum;intro i _
    have v : ContDiffAt ℝ 2 (fun z : V=>z i) x:=(ContinuousLinearMap.proj i : V→L[ℝ]ℝ).contDiff.contDiffAt
    exact (v.sub contDiffAt_const).mul (v.sub contDiffAt_const)
  have pos : 0<f x:=lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun h=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)))
  exact (sm.sqrt pos.ne').log (Real.sqrt_pos.mpr pos).ne'

/-- The two actual target profiles have joint C¹ regularity globally in
angular parameters, including on the cut, from local Cartesian regularity
on the complete physical unit section. -/
theorem punctured_inverse_profiles (G : V→V) (P : V→ℝ) (q p : V) (T : Mat) (ot : T.transpose*T=1)
    (rg : ∀ y,y≠p → G y≠q ∧ ContDiffAt ℝ 2 G y) (rp : ∀ x,x≠q → ContDiffAt ℝ 1 P x) :
    ContDiff ℝ 1 (inverseRadiusProfile G q p T) ∧ ContDiff ℝ 1 (inversePressureProfile G P p T) := by
  have d (b : ℝ×ℝ) := rg _ (unit_mark_noncentral p T ot b)
  constructor
  · apply contDiff_iff_contDiffAt.mpr;intro b
    have h : ContDiffAt ℝ 2 (G ∘ regularShellMark p T) b:=(d b).2.comp b (regular_shell_mark_smooth p T).contDiffAt
    exact ((show ContDiffAt ℝ 2 (centeredLogRadius q) ((G ∘ regularShellMark p T) b) from centered_log_radius_smooth q _ (d b).1).comp b h).of_le (by decide)
  · apply contDiff_iff_contDiffAt.mpr;intro b
    have h : ContDiffAt ℝ 1 (G ∘ regularShellMark p T) b:=((d b).2.comp b (regular_shell_mark_smooth p T).contDiffAt).of_le (by decide)
    exact (show ContDiffAt ℝ 1 P ((G ∘ regularShellMark p T) b) from rp _ (d b).1).comp b h

end
end Ericksen.Plane.Dilation
