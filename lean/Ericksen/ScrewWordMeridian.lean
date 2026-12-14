import Ericksen.PitchedWordEquivariance
import Ericksen.PhysicalWordRotation
import Ericksen.MeridianWordRecurrence

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility ScrewExterior
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)


/-- Every order of the normalized material strain is measured by one actual Cartesian placement in a fixed ruler along a screw meridian. -/
theorem screw_meridian_word_patch {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (push : forwardMatch h s t)
    {c x : V} (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (y : P) (py : 0<y 0)
    (point : h.chart.base.coords=m.atCoord (y 0) (y 1)) :
    let D := meridianScrewRuler m
    ∀ᶠ q in 𝓝 y,∀ w i j,screwWord d (dot s.spin s.spin) w i j (measuredScrewGerm h s t y q)=
      (q 0)^w.length*rulerWord D (fun z=>sourceGram h D z i j) w (m.atCoord (q 0) (q 1)) := by
  intro D
  let at_ := fun q : P=>m.atCoord (q 0) (q 1)
  have ct : Continuous at_ := by unfold at_ PhysicalMeridian.atCoord; fun_prop
  have near : Tendsto at_ (𝓝 y) (𝓝 h.chart.base.coords) := by rw [point]; exact ct.continuousAt.tendsto
  have positive : ∀ᶠ q : P in 𝓝 y,0<q 0 := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds py
  filter_upwards [positive,near.eventually (based_meridian_rebase h),
    near.eventually (eventually_eventually_nhds.mpr push)] with q pq rb motion
  obtain ⟨hx,b,chart,axes⟩ := rb
  have mark : b.chart.base.coords=at_ q := by rw [chart]; rfl
  have match_ : forwardMatch b s t := by unfold forwardMatch; rw [chart]; exact motion
  have rad : orbitRadiusSq s c b.chart.base.coords=(q 0)^2 := mark ▸ (m.coordinate_readings pq (q 1)).2
  have value : screwStateMark b s t (q 0)=measuredScrewGerm h s t y q := by
    rw [screw_source_reading_slice h pos inj s t ss axis m y py point,←screw_source_reading_mark b]
    unfold screwSourceReading chartMeridianState chartMeridianVelocity
    rw [chart,axes]; rfl
  intro w i j
  have law := screw_word_original b pos inj s t ss match_ axis pq rad w i j
  dsimp only at law
  rw [value,mark,physical_screw_basis_on_meridian s ss axis m pq] at law
  unfold sourceGram at law ⊢; rw [chart] at law; exact law

/-- The two meridian input fields act on a Cartesian point as material radius times the corresponding fixed Euclidean unit direction. -/
theorem screw_meridian_input {s : Generator 0} {c x : V} (m : PhysicalMeridian s c x) (y : P) (b : Fin 2) :
    fderiv ℝ (fun q : P=>m.atCoord (q 0) (q 1)) y (meridianInputField b y)=
      (y 0) • meridianScrewRuler m (meridianAxis b) := by
  let e := fun i : Fin 2=>(ContinuousLinearMap.proj i : P →L[ℝ] ℝ)
  have h := ((((e 0).hasFDerivAt (x:=y)).smul_const (m.basis (basisVector 0))).const_add m.origin).add
    (((e 1).hasFDerivAt (x:=y)).smul_const (m.basis (basisVector 1)))
  change fderiv ℝ (fun q : P=>m.origin+e 0 q • m.basis (basisVector 0)+e 1 q • m.basis (basisVector 1)) y _=_
  rw [h.fderiv]
  fin_cases b <;> simp [meridianScrewRuler,meridianAxis,meridianInputField,e,Pi.basisFun_apply]

/-- All ordered strain derivatives represent the stationary meridian operators after restoring the length weight of each Cartesian derivative. -/
theorem actual_screw_word_meridian {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l : ℝ} {x} (mem : x∈screwLocus d G H k l) (w : List (Fin 3)) (i j : Fin 3) (b : Fin 2) :
    lieReading (screwWord d G w i j) (screwStateField d G b) x=
      (if b=0 then (w.length:ℝ) else 0)*screwWord d G w i j x+screwWord d G (meridianAxis b::w) i j x := by
  obtain ⟨f,s,t,c,r,pr,ss,_,hg,_,axis,rad,push,_,_,rfl⟩ := mem
  subst G
  have off : foot s.spin (f.chart.base.coords-c)≠0 := by
    intro he; change dot (foot s.spin _) (foot s.spin _)=r^2 at rad
    rw [he] at rad; simp [dot] at rad; exact (pow_pos pr 2).ne' rad.symm
  obtain ⟨m⟩ := physical_meridian_exists s c f.chart.base.coords ss off
  have base : f.chart.base.coords=m.atCoord m.radius 0 := by simpa [PhysicalMeridian.atCoord] using m.based
  have sq := (m.coordinate_readings m.positive 0).2
  rw [←base,rad] at sq
  have same : m.radius=r := by nlinarith [m.positive]
  rw [same] at base
  let G := dot s.spin s.spin
  let y : P := ![r,0]
  let D := meridianScrewRuler m
  let X := fun q : P=>m.atCoord (q 0) (q 1)
  let Ξ := measuredScrewGerm f s t y
  let U := rulerWord D (fun z=>sourceGram f D z i j) w
  have patch := screw_meridian_word_patch f pos inj s t ss push axis m y pr base
  have eq : screwWord d G w i j ∘ Ξ =ᶠ[𝓝 y] fun q=>(q 0)^w.length*(U ∘ X) q := patch.mono fun q e=>e w i j
  have sy : X y=f.chart.base.coords := base.symm
  have dx : DifferentiableAt ℝ X y := by dsimp [X,PhysicalMeridian.atCoord]; fun_prop
  have du : DifferentiableAt ℝ U (X y) := sy.symm ▸ (source_word_smooth f D f.chart.hasBase w i j).differentiableAt (by simp)
  have dp : DifferentiableAt ℝ (fun q : P => (q 0)^w.length) y := ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ).differentiableAt).pow _
  obtain ⟨sm,fields⟩ := measured_screw_germ_jets f s t y pr pos inj push
  have deriv := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (meridianInputField b y)
  rw [fderiv_comp _ (screw_word_analytic ..).differentiableAt (sm.differentiableAt (by decide)),
    (dp.hasFDerivAt.mul (du.hasFDerivAt.comp y dx.hasFDerivAt)).fderiv] at deriv
  change fderiv ℝ (screwWord d G w i j) (Ξ y) (fderiv ℝ Ξ y (meridianInputField b y))=
    (y 0)^w.length*fderiv ℝ U (X y) (fderiv ℝ X y (meridianInputField b y))+
    U (X y)*fderiv ℝ (fun q : P=>(q 0)^w.length) y (meridianInputField b y) at deriv
  rw [show fderiv ℝ Ξ y (meridianInputField b y)=_ from fields b,
    show fderiv ℝ X y (meridianInputField b y)=_ from screw_meridian_input m y b,
    radius_power_weight,map_smul,smul_eq_mul] at deriv
  have mark : Ξ y=screwStateMark f s t r := measured_screw_germ_mark f s t y
  rw [←mark]
  unfold lieReading
  rw [deriv,patch.self_of_nhds w i j,patch.self_of_nhds (meridianAxis b::w) i j]
  change (y 0)^w.length*((y 0)*fderiv ℝ U (X y) (D (meridianAxis b)))+U (X y)*(_*(y 0)^w.length)=
    _*((y 0)^w.length*U (X y))+(y 0)^(w.length+1)*fderiv ℝ U (X y) (D (meridianAxis b))
  rw [pow_succ]; ring

end
end Ericksen.Plane.CylinderModes
