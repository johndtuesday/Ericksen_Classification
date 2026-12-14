import Ericksen.PolarCoherentHelicity
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A unit director whose Cartesian derivatives are bounded after scaling
by radius has helicity bounded after the same single power of radius. -/
theorem pole_scaled_helicity_bound {A : V → V} {x : V} (da : DifferentiableAt ℝ A x) {r K : ℝ}
    (pr : 0≤r) (unit : ∀ j,|A x j|≤1) (raw : ∀ i j,r*|fderiv ℝ A x (basisVector i) j|≤K) :
    r*|directorHelicity A x|≤6*K := by
  let J:=fderiv ℝ A x
  have jet (i j) : partialD i (fun z=>A z j) x=J (basisVector i) j :=
    congrArg (fun L : V →L[ℝ] ℝ => L (basisVector i))
      (((ContinuousLinearMap.proj (R:=ℝ) j : V →L[ℝ] ℝ).hasFDerivAt.comp x da.hasFDerivAt).fderiv)
  have col (k i j : Fin 3) : r*|A x k*(J (basisVector i) j-J (basisVector j) i)|≤2*K := calc
    _ ≤ r*(|J (basisVector i) j|+|J (basisVector j) i|) := by
      rw [abs_mul];apply mul_le_mul_of_nonneg_left _ pr
      simpa only [one_mul] using mul_le_mul (unit k) (show |J (basisVector i) j-J (basisVector j) i|≤_ from abs_sub _ _) (abs_nonneg _) zero_le_one
    _ ≤ _ := by rw [mul_add];linarith only [raw i j,raw j i]
  let u:=A x 0*(J (basisVector 1) 2-J (basisVector 2) 1)
  let v:=A x 1*(J (basisVector 2) 0-J (basisVector 0) 2)
  let w:=A x 2*(J (basisVector 0) 1-J (basisVector 1) 0)
  have eq : directorHelicity A x=u+v+w:=by simp [directorHelicity,dot,Fin.sum_univ_three,jet,u,v,w]
  rw [eq]
  have bound : |u+v+w|≤|u|+|v|+|w|:=(abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
  apply (mul_le_mul_of_nonneg_left bound pr).trans
  simp only [mul_add]
  linarith only [show r*|u|≤2*K from col 0 1 2,show r*|v|≤2*K from col 1 2 0,show r*|w|≤2*K from col 2 0 1]

/-- On the separated unit-height slab the actual, coherently marked
Cartesian helicities grow at most inversely with radius. -/
theorem pole_slab_scaled_helicity {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) :
    ∃ M : ℝ,0≤M ∧ ∀ x : V,0<x 0 → x 0≤1/2 → |x 2|∈Icc (1/2) 2 → ∀ j,(x 0)*|poleRadiusHelicity g j x|≤M := by
  obtain ⟨K,pk,raw⟩:=pole_separated_director_rates g pos inj H (1/2) 2 (by norm_num) (by norm_num)
  refine ⟨6*K,by positivity,?_⟩
  intro x px cap slab j
  let f:=g.frame (poleRadiusLabel x)
  have unit:= (pole_director_germ pos inj f).self_of_nhds.1
  apply pole_scaled_helicity_bound (pole_director_differentiable pos inj f j) px.le (fun a=>pole_ruler_entry_le_one unit j a)
  intro i a
  have h:=raw (x 2) slab ![Real.log (x 0),x 1] (by simp [Real.exp_log px];exact ⟨by linarith,by simpa using cap⟩) j a
  simpa [Real.exp_log px,f,poleRadiusLabel] using h.1 i

/-- Subquadratic growth in the form u|h(u)| ≤ M is enough to contradict
the inverse-square transport lower bound on a complete positive-radius line. -/
theorem pole_inverse_radius_twist_zero {h v : ℝ → ℝ} {b C M : ℝ} (pb : 0<b) (pc : 0≤C) (pm : 0≤M)
    (reg : ∀ t∈Ioc 0 b,HasDerivAt h (v t) t)
    (law : ∀ t∈Ioc 0 b,|v t+(2/t)*h t|≤C*|h t|)
    (bound : ∀ t∈Ioc 0 b,t*|h t|≤M) : h b=0 := by
  have lim : Tendsto (fun u : ℝ=>u*(M*Real.exp (C*b))) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((continuous_id.mul continuous_const).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  have z : b^2*|h b|≤0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pb).filter_mono nhdsWithin_le_nhds] with u hu ub
    have pu : 0<u:=hu
    have sub (t) (ht : t∈Icc u b) : t∈Ioc 0 b:=⟨pu.trans_le ht.1,ht.2⟩
    apply (pole_principal_line_growth pu ub.le (fun t ht=>reg t (sub t ht)) (fun t ht=>law t (sub t ht))).trans
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self b pu.le) pc)
    have le:=mul_le_mul (bound u ⟨pu,ub.le⟩) e (Real.exp_pos _).le pm
    calc u^2*|h u| *Real.exp (C*(b-u))=u*((u*|h u|)*Real.exp (C*(b-u))) := by ring
         _ ≤ _ :=mul_le_mul_of_nonneg_left le pu.le
  by_contra hn;exact (not_lt_of_ge z) (mul_pos (sq_pos_of_pos pb) (abs_pos.mpr hn))

/-- Along an actual lifted principal arc the coherent physical helicity
has radial derivative −2 h div(e)/eᵣ, in the local signed ruler at each mark. -/
theorem pole_principal_helicity_derivative {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) {f : ℝ → V} {t : ℝ}
    (px : 0<f t 0) (nr : dot (tubeRadialUnit (f t 1)) (poleRadiusDirector g j (f t))≠0)
    (ode : HasDerivAt f (poleRadiusVelocity g j (f t)) t) :
    let a:=g.frame (poleRadiusLabel (f t))
    let A:=poleDirector a j
    let x:=a.chart.base.coords
    let r:=dot (tubeRadialUnit (f t 1)) (A x)
    HasDerivAt (fun s=>poleRadiusHelicity g j (f s)) ((-2*vectorDiv A x*directorHelicity A x)/r) t := by
  intro a A x r
  let C (s : ℝ):=cyl (f s 0) (f s 1) (f s 2)
  have mk : x=C t:=by simp [x,a,g.mark,poleRadiusLabel,tubeLogPosition,Real.exp_log px,C]
  have value : poleRadiusDirector g j (f t)=A x:=by simp [A,x,a,poleRadiusDirector,g.mark]
  have D:=pole_cartesian_principal_path g j ode px.ne' nr
  have reg:=(director_helicity_regular (pole_director_two pos inj a j)).differentiableAt le_rfl
  change DifferentiableAt ℝ (directorHelicity A) x at reg
  have eq:=pole_material_helicity_own_line pos inj a j
  change fderiv ℝ (directorHelicity A) x (A x)=_ at eq
  have path : HasDerivAt (fun s=>directorHelicity A (C s)) ((-2*vectorDiv A x*directorHelicity A x)/r) t := by
    have atC := mk ▸ reg
    apply (atC.hasFDerivAt.comp_hasDerivAt t D).congr_deriv
    change (fderiv ℝ (directorHelicity A) (C t)) (poleRadialTangent _ _)=_
    rw [←mk,poleRadialTangent,value,map_smul,eq]
    change r⁻¹*_=_
    ring
  exact path.congr_of_eventuallyEq (ode.continuousAt.tendsto.eventually (pole_radius_helicity_germ g pos inj j (f t) px))
end
end Ericksen.Plane.Dilation
