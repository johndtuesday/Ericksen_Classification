import Ericksen.DirectorCurlForce

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix

/-- The local pressure derivative in the unit director direction equals its divergence. -/
theorem director_pressure_along {e : V → V} {p : V → ℝ} {x : V}
    (de : DifferentiableAt ℝ e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (bal : pressureBalances (Tilt.tensor e e) p x) : along e p x=vectorDiv e x := by
  have read := (pressure_reads_force bal).self_of_nhds.2 (e x)
  exact read.trans (by simpa using director_aligned_force e x (e x) 1 de unit (one_smul _ _).symm)

/-- Taking curl after multiplying the signed director by the exponential of
its local balancing pressure produces exactly its weighted helicity current. -/
theorem director_pressure_curl {e : V → V} {p : V → ℝ} {x : V}
    (de : DifferentiableAt ℝ e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (bal : pressureBalances (Tilt.tensor e e) p x) :
    directorCurl (fun y=>Real.exp (p y) • e y) x = (Real.exp (p x)*directorHelicity e x) • e x := by
  let q := Real.exp ∘ p
  have pressure := bal.self_of_nhds
  have dq := (Real.hasDerivAt_exp (p x)).comp_hasFDerivAt x pressure.1.hasFDerivAt
  have grad : (fun i=>partialD i q x)=q x • divergence (Tilt.tensor e e) x := by
    ext i
    change fderiv ℝ (Real.exp ∘ p) x _=Real.exp (p x)*_
    rw [dq.fderiv,pressure.2 i]; rfl
  change directorCurl (fun y=>q y • e y) x=_
  rw [director_curl_smul q e dq.differentiableAt de,grad]
  have scale := congrArg (fun v : V=>q x • v) (director_force_cross de unit)
  simpa only [LinearMap.map_smul₂,smul_add,smul_smul,q,Function.comp_apply] using scale

/-- The weighted helicity current has zero Cartesian divergence on the actual
pressure germ. Equality with a curl is differentiated only after obtaining C² pressure. -/
theorem director_helicity_current_conserved {e : V → V} {p : V → ℝ} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (bal : pressureBalances (Tilt.tensor e e) p x) :
    vectorDiv (fun y=>(Real.exp (p y)*directorHelicity e y) • e y) x=0 := by
  have germ : directorCurl (fun y=>Real.exp (p y) • e y) =ᶠ[𝓝 x]
      fun y=>(Real.exp (p y)*directorHelicity e y) • e y := by
    filter_upwards [reg.eventually (by decide),unit.eventuallyEq_nhds,eventually_eventually_nhds.mpr bal] with y he hu hp
    exact director_pressure_curl (he.differentiableAt (by decide)) hu hp
  have div_eq : ∀ i : Fin 3, partialD i (fun y=>directorCurl (fun z=>Real.exp (p z) • e z) y i) x =
      partialD i (fun y=>((Real.exp (p y)*directorHelicity e y) • e y) i) x := by
    intro i
    apply pd_congr (i:=i)
    exact germ.mono fun y h=>congrFun h i
  have closed := director_div_curl_zero ((director_pressure_regular reg bal).exp.smul reg)
  unfold vectorDiv at closed ⊢
  simpa only [div_eq] using closed

/-- Own-line law for Cartesian helicity from the differentiable local pressure
of a C² unit director. The assertion holds also where helicity vanishes. -/
theorem director_own_line {e : V → V} {x : V} (reg : ContDiffAt ℝ 2 e x)
    (unit : (fun z=>dot (e z) (e z)) =ᶠ[𝓝 x] fun _=>1)
    (potential : ∃ p,pressureBalances (Tilt.tensor e e) p x) :
    along e (directorHelicity e) x= -2*vectorDiv e x*directorHelicity e x := by
  obtain ⟨p,bal⟩ := potential
  have de := reg.differentiableAt (by decide)
  have dp := bal.self_of_nhds.1
  have dh := (director_helicity_regular reg).differentiableAt le_rfl
  have dq := (Real.hasDerivAt_exp (p x)).comp_hasFDerivAt x dp.hasFDerivAt
  have closed := director_helicity_current_conserved reg unit bal
  let q := Real.exp ∘ p
  change vectorDiv (fun y=>(q y*directorHelicity e y) • e y) x=0 at closed
  rw [Tilt.vdiv_smul (dq.differentiableAt.mul dh) de,Tilt.along_product e dq.differentiableAt dh] at closed
  have deriv : along e q x=q x*vectorDiv e x := by
    rw [show along e q x=q x*along e p x from Tilt.along_profile e dp (Real.hasDerivAt_exp _),
      director_pressure_along de unit bal]
  change q x * directorHelicity e x * vectorDiv e x +
    (q x * along e (directorHelicity e) x + directorHelicity e x * along e q x)=0 at closed
  rw [deriv] at closed
  have prod : q x*(along e (directorHelicity e) x + 2*vectorDiv e x*directorHelicity e x)=0 := by
    linear_combination closed
  have vanish := (mul_eq_zero.mp prod).resolve_left (Real.exp_pos (p x)).ne'
  linarith only [vanish]

end
end Ericksen.Plane.Dilation
