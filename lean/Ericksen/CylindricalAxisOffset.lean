import Ericksen.BasedTwistedAxisFamily
import Ericksen.CylinderRadiusContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A one-sided open sector of two continuous Cartesian parameter maps
gives equality of their traces along the axis for an interval of angles. -/
theorem cylindrical_sector_edge {F G : V→V} {θ z:ℝ}
    (reg : ∀ᶠ v in 𝓝 (![0,θ,z] : V),ContinuousAt F v ∧ ContinuousAt G v)
    (sector : ∀ᶠ v in 𝓝 (![0,θ,z] : V),0<v 0 → F v=G v) :
    ∀ᶠ s:ℝ in 𝓝 θ,F ![0,s,z]=G ![0,s,z] := by
  let v (s r:ℝ):V:=![r,s,z]
  have c : Continuous (fun s=>v s 0):=by apply continuous_pi;intro i;fin_cases i <;> dsimp [v] <;> fun_prop
  filter_upwards [c.continuousAt.eventually (reg.and (eventually_eventually_nhds.mpr sector))] with s h
  have cc : Continuous (v s):=by apply continuous_pi;intro i;fin_cases i <;> dsimp [v] <;> fun_prop
  have lim : Tendsto (v s) (𝓝[>] 0) (𝓝 (v s 0)):=cc.continuousAt.continuousWithinAt.tendsto
  apply tendsto_nhds_unique_of_eventuallyEq (h.1.1.tendsto.comp lim) (h.1.2.tendsto.comp lim)
  filter_upwards [lim.eventually h.2,self_mem_nhdsWithin] with r hr hp
  exact hr hp

/-- B.17 at a material F3 axis. If the spatial radial square there is
nonnegative, continuity on a three-dimensional sector and nonzero volume
force its offset to vanish. Positive target radius at the material axis is
excluded before forming the Cartesian derivative used for the unit frequency. -/
theorem cylindrical_axis_offset_zero {F : V→V} {A C k δ a b z θ:ℝ}
    (vol : A*(k*b-δ*a)=1) (nonneg : 0≤C)
    (cont : ∀ᶠ x in 𝓝 (![0,0,z] : V),ContinuousAt F x)
    (sector : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ v in 𝓝 (![0,θ,z] : V),0<v 0 → F (F3.source v)=f.current v) :
    C=0 ∧ a=0 := by
  let v:V:=![0,θ,z];let f:=Family.cylinderCylinder A C k δ a b vol
  have zero (s:ℝ):F3.source ![0,s,z]=(![0,0,z] : V):=by ext i;fin_cases i <;> simp [F3.source,cyl]
  have l : Tendsto F3.source (𝓝 v) (𝓝 (![0,0,z] : V)):=zero θ ▸ (F3.source_smooth v).continuousAt.tendsto
  have reg : ∀ᶠ q in 𝓝 v,ContinuousAt (F ∘ F3.source) q ∧ ContinuousAt f.current q:=by
    filter_upwards [l.eventually cont] with q h
    refine ⟨h.comp (F3.source_smooth q).continuousAt,?_⟩
    apply continuousAt_pi.mpr;intro i;fin_cases i <;> dsimp [Family.current,f,cyl] <;> fun_prop
  have edge:=cylindrical_sector_edge reg sector
  let Z:=F (![0,0,z] : V)
  have eq : ∀ᶠ s:ℝ in 𝓝 θ,cyl (Real.sqrt C) (k*s+δ*z) (a*s+b*z)=Z:=by
    filter_upwards [edge] with s h
    change F (F3.source ![0,s,z])=f.current ![0,s,z] at h
    simpa [f,Family.current,zero,Z] using h.symm
  have t:=((hasDerivAt_id θ).const_mul k).add_const (δ*z)
  have d₁:=t.cos.const_mul (Real.sqrt C);have d₂:=t.sin.const_mul (Real.sqrt C)
  have d₃:=((hasDerivAt_id θ).const_mul a).add_const (b*z)
  have e₁:=d₁.unique ((hasDerivAt_const θ (Z 0)).congr_of_eventuallyEq (eq.mono fun s h=>congrFun h 0))
  have e₂:=d₂.unique ((hasDerivAt_const θ (Z 1)).congr_of_eventuallyEq (eq.mono fun s h=>congrFun h 1))
  have e₃:=d₃.unique ((hasDerivAt_const θ (Z 2)).congr_of_eventuallyEq (eq.mono fun s h=>congrFun h 2))
  have az : a=0:=by simpa using e₃
  have kn : k≠0:=by intro h;simpa [az,h] using vol
  refine ⟨?_,az⟩
  by_contra live
  have rad:=(Real.sqrt_pos.mpr (lt_of_le_of_ne nonneg (Ne.symm live))).ne'
  have es : Real.sin (k*θ+δ*z)=0:=by
    simp only [id_eq,mul_one] at e₁
    rcases mul_eq_zero.mp e₁ with h|h
    · exact (rad h).elim
    · rcases mul_eq_zero.mp h with h|h
      · simpa using h
      · exact (kn h).elim
  have ec : Real.cos (k*θ+δ*z)=0:=by
    simp only [id_eq,mul_one] at e₂
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_left rad)).resolve_right kn)
  have h:=Real.sin_sq_add_cos_sq (k*θ+δ*z);rw [es,ec] at h;norm_num at h
end
end Ericksen.Variable
