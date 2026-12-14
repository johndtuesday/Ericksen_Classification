import Ericksen.PhysicalCartesianWords

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- One rebased meridian patch reads every ordered Cartesian derivative in
the same physical ruler, with the radius raised to its derivative order. -/
theorem meridian_word_patch {d : V} (f : BasedFrame d) (s t : Generator 0) (y : P)
    (hy : 0<y 0) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0)
    (pure : dot s.spin s.translation=0) (push : forwardMatch f s t)
    (rad : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin) :
    let G := dot s.spin s.spin
    let D := physicalDirections f s (y 0)
    ∃ Ξ : P → AugmentedIndex → ℝ, Ξ y=normMark f t (y 0) ∧ DifferentiableAt ℝ Ξ y ∧
      (∀ b,fderiv ℝ Ξ y (meridianInputField b y)=stateField d G b (Ξ y)) ∧
      ∀ᶠ q in 𝓝 y,∀ w i j,markedWord d G w i j (Ξ q)=
        (q 0)^w.length*rulerWord D (fun z => sourceGram f D z i j) w (sourceMeridianSlice f s y q) := by
  intro G D
  obtain ⟨g,u,gy,agreement,reb⟩ := local_meridian_chart_family f s t y
  let Ξ := realAugmentedPoint ∘ rotationReading (fun q => (g q).state) u
  let X := sourceMeridianSlice f s y
  let H := placedMeridianSlice f s y
  have val : u y=chartMeridianVelocity f t f.point := by
    simpa [Function.comp_apply,placed_meridian_slice_mark] using agreement.2.self_of_nhds
  have vel := chart_velocity_material_value f s t (y 0) hy pos inj push
  have jets := chart_agreement_meridian_jets g u s t y hy pos inj (gy ▸ agreement) (gy ▸ push)
    (by rw [gy,val]; exact vel)
  refine ⟨Ξ,?_, jets.1.differentiableAt (by decide),jets.2,?_⟩
  · dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [gy,val]
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hy
  have src : Tendsto X (𝓝 y) (𝓝 f.chart.base.coords) := source_meridian_slice_mark f s y ▸
    (source_meridian_slice_smooth f s y).continuous.continuousAt.tendsto
  filter_upwards [positive,reb,orientation_of_rebases f g s y hy pos inj reb,agreement.2,
    src.eventually (eventually_eventually_nhds.mpr push)] with q hq rb orient uv mov
  obtain ⟨hx,chart,axes⟩ := rb
  have mark : (g q).chart.base.coords=X q := by rw [chart]; rfl
  have point : (g q).point=H q := by unfold BasedFrame.point; rw [chart]; rfl
  have vq : u q=chartMeridianVelocity (g q) t (g q).point := by rw [point]; simpa [Function.comp_apply,chartMeridianVelocity,axes,H] using uv
  have xi : Ξ q=normMark (g q) t (q 0) := by dsimp [Ξ,realAugmentedPoint,rotationReading,normMark]; rw [vq]
  have pushq : forwardMatch (g q) s t := by unfold forwardMatch; rw [chart]; exact mov
  have dir := constant_meridian_ruler f (g q) s y q hy.ne' hq.ne' (fun h => ss (dotProduct_self_eq_zero.mp h)) pure mark orient
  have radq : speedSq s (g q).chart.base.coords=(q 0)^2*dot s.spin s.spin := by
    unfold speedSq at rad ⊢
    rw [mark,slice_pure_velocity f s y q hy.ne' (fun e => ss (dotProduct_self_eq_zero.mp e)) pure]
    change dotProduct ((q 0/y 0) • _) ((q 0/y 0) • _) = _
    rw [smul_dotProduct,dotProduct_smul]
    change q 0/y 0*(q 0/y 0*dot (s.field f.chart.base.coords) (s.field f.chart.base.coords))=_
    rw [rad]; field_simp [hy.ne']; ring
  intro w i j
  rw [xi,marked_word_original _ s t hq ss pure pos inj pushq radq,dir,mark]; unfold sourceGram; rw [chart]; rfl

/-- Radial weight of the length unit in a normalized Cartesian derivative.
Axial differentiation leaves that length unchanged. -/
theorem radius_power_weight (y : P) (n : ℕ) (b : Fin 2) :
    fderiv ℝ (fun q : P => (q 0)^n) y (meridianInputField b y)=
      (if b=0 then (n:ℝ) else 0)*(y 0)^n := by
  have der := (hasDerivAt_pow n (y 0)).comp_hasFDerivAt y (ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (fun q : P => ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ) q)^n) y _=_
  rw [show fderiv ℝ (fun q : P => ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ) q)^n) y=_ from der.fderiv]
  cases n <;> fin_cases b <;> simp [meridianInputField,Pi.basisFun_apply,pow_succ] <;> ring

/-- Prepending a radial or axial Cartesian derivative amounts to differentiating
the state reading along its meridian field and removing the radial length weight. -/
theorem actual_word_meridian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈actualLocus d G H k l) (w : List (Fin 3)) (i j : Fin 3) (b : Fin 2) :
    lieReading (markedWord d G w i j) (stateField d G b) x=
      (if b=0 then (w.length:ℝ) else 0)*markedWord d G w i j x+
        markedWord d G (meridianAxis b::w) i j x := by
  obtain ⟨f,s,t,r,hr,ss,_,hg,_,pure,_,push,rad,_,_,rfl⟩ := mem
  subst G
  let G := dot s.spin s.spin
  let y : P := ![r,0]
  let D := physicalDirections f s r
  let X := sourceMeridianSlice f s y
  let T := fun z => sourceGram f D z i j
  let U := rulerWord D T w
  obtain ⟨Ξ,base,diff,fields,patch⟩ := meridian_word_patch f s t y hr pos inj ss pure push rad
  have eq : markedWord d G w i j ∘ Ξ =ᶠ[𝓝 y] fun q => (q 0)^w.length*(U ∘ X) q := patch.mono fun q h => h w i j
  have sy : X y=f.chart.base.coords := source_meridian_slice_mark ..
  have dx : DifferentiableAt ℝ X y := (source_meridian_slice_smooth f s y).contDiffAt.differentiableAt (by decide)
  have du : DifferentiableAt ℝ U (X y) := sy.symm ▸ (source_word_smooth f D f.chart.hasBase w i j).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ (fun q : P => (q 0)^w.length) y := ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).differentiableAt).pow _
  have deriv := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (meridianInputField b y)
  rw [fderiv_comp _ (marked_word_analytic ..).differentiableAt diff,
    (dp.hasFDerivAt.mul (du.hasFDerivAt.comp y dx.hasFDerivAt)).fderiv] at deriv
  change fderiv ℝ (markedWord d G w i j) (Ξ y) (fderiv ℝ Ξ y (meridianInputField b y))=
    (y 0)^w.length * fderiv ℝ U (X y) (fderiv ℝ X y (meridianInputField b y))+
    U (X y)*fderiv ℝ (fun q : P => (q 0)^w.length) y (meridianInputField b y) at deriv
  rw [fields,base,radius_power_weight,show fderiv ℝ X y (meridianInputField b y)=_ from slice_ruler_inputs f s y y b,map_smul,smul_eq_mul,sy] at deriv
  rw [show y 0=r from rfl] at deriv
  dsimp only [G] at deriv
  unfold lieReading
  rw [deriv,marked_word_original f s t hr ss pure pos inj push rad,marked_word_original f s t hr ss pure pos inj push rad]
  change r^w.length*(r*fderiv ℝ U _ (D (meridianAxis b)))+U _*((if b=0 then (w.length:ℝ) else 0)*r^w.length)=
    _*(r^w.length*U _)+r^(w.length+1)*fderiv ℝ U _ (D (meridianAxis b))
  rw [pow_succ]; ring

end
end Ericksen.Plane.CylinderModes
