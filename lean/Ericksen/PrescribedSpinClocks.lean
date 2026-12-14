import Ericksen.CompactSpinMeridian

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- The Cartesian rebase of a specified physical representative yields a
joint meridian patch preserving both spin vectors, both slopes and the
source radius law. The signed pushforwards are the original polynomial fields. -/
theorem prescribed_spin_patch {d S T : V} {k l : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {x} (mem : x∈prescribedSpinMarks d S T k l) :
    ∃ (y : P) (Ξ : P → AugmentedIndex → ℝ),0<y 0 ∧ Ξ y=x ∧
      ∀ᶠ q in 𝓝 y,Ξ q∈prescribedSpinMarks d S T k l ∧ ContDiffAt ℝ 2 Ξ q ∧
        ∀ i,fderiv ℝ Ξ q (meridianInputField i q)=stateField d (dot S S) i (Ξ q) := by
  obtain ⟨w,ss,ts,read⟩ := mem
  let y : P := ![w.radius,0]
  have hy : 0<y 0 := w.positive
  have nonzero : dot w.material.spin w.material.spin≠0 := fun e => w.material_nonzero (dotProduct_self_eq_zero.mp e)
  obtain ⟨g,Ξ,_,base,near⟩ := local_physical_patch w.frame w.material w.spatial y hy pos inj w.material_nonzero w.matched
  refine ⟨y,Ξ,hy,base.trans read,?_⟩
  filter_upwards [near] with q hq
  obtain ⟨p,src,norm,pair,forward,reverse,sm,jets⟩ := hq
  have speed : speedSq w.material (g q).chart.base.coords=(q 0)^2*dot S S := by
    change dotProduct _ _=_
    rw [src,slice_pure_velocity w.frame w.material y q hy.ne' nonzero w.material_pure,smul_dotProduct,dotProduct_smul]
    change (q 0/w.radius)*(q 0/w.radius*speedSq w.material w.frame.chart.base.coords)=_
    rw [w.measured]; field_simp [w.positive.ne']; ring
  let v : FixedRotationMark d (dot S S) (dot T T) k l :=
    ⟨g q,w.material,w.spatial,q 0,p,w.material_nonzero,w.spatial_nonzero,w.material_norm,w.spatial_norm,
      w.material_pure,w.spatial_pure,pair,speed,forward.trans w.forward,reverse.trans w.reverse⟩
  exact ⟨⟨v,ss,ts,norm.symm⟩,sm,w.material_norm ▸ jets⟩

/-- Either normalized physical clock has a two-sided local solution in the
same prescribed-spin locus, through any member and at any prescribed time. -/
theorem prescribed_spin_clock_germ {d S T : V} {k l : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (i : Fin 2) {x} (mem : x∈prescribedSpinMarks d S T k l) (t : ℝ) :
    ∃ f : ℝ → AugmentedIndex → ℝ,f t=x ∧ ∀ᶠ s in 𝓝 t,
      f s∈prescribedSpinMarks d S T k l ∧ HasDerivAt f (stateField d (dot S S) i (f s)) s := by
  obtain ⟨y,Ξ,_,mark,near⟩ := prescribed_spin_patch pos inj mem
  let path := fun s : ℝ => meridianTimePath i y (s-t)
  have dp (s) : HasDerivAt path (meridianInputField i (path s)) s := by
    simpa only [path,Function.comp_def,id_eq,one_smul] using
      (meridian_time_path_derivative i y (s-t)).scomp s ((hasDerivAt_id s).sub_const t)
  have base : path t=y := by simp [path,meridian_time_path_base]
  refine ⟨Ξ ∘ path,by simpa only [Function.comp_apply,base] using mark,?_⟩
  have cv : Tendsto path (𝓝 t) (𝓝 y) := base ▸ (dp t).continuousAt.tendsto
  filter_upwards [cv.eventually near] with s q
  exact ⟨q.1,(q.2.2 i) ▸ (q.2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (dp s)⟩

/-- Starting at any actually occupied prescribed-spin mark and any positive
reference radius constructs a bounded complete normalized meridian through
that state. Each of its values still has both original Cartesian spin vectors. -/
theorem complete_prescribed_spin_meridian {d S T : V} {k l : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : S≠0) (nt : T≠0) {x} (mem : x∈prescribedSpinMarks d S T k l) {r₀ : ℝ} (pr : 0<r₀) :
    ∃ z : ℝ → ℝ → AugmentedIndex → ℝ,z 0 r₀=x ∧ IsCompact (meridianStateClosure z) ∧
      meridianStateClosure z⊆prescribedSpinMarks d S T k l ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (z i) (r⁻¹ • stateField d (dot S S) 0 (z i r)) r) ∧
      (∀ r : ℝ,0<r → ∀ i,HasDerivAt (fun t => z t r) (r⁻¹ • stateField d (dot S S) 1 (z i r)) i) := by
  have closed := prescribed_spin_closed (S:=S) (T:=T) (k:=k) (l:=l) pos inj
  have compact := prescribed_spin_compact pos inj ns nt k l
  have endpt : finiteMeridianStates (prescribedSpinMarks d S T k l) (stateField d (dot S S) 0) (stateField d (dot S S) 1) x⊆prescribedSpinMarks d S T k l := by
    rintro _ ⟨_,_,t,a,_,rfl,law⟩; exact (law t right_mem_uIcc).1
  obtain ⟨z,mark,vals,rad,ax⟩ := finite_meridian_development closed compact
    (polynomial_velocity_smooth_all (normalizedRadialPoly d (dot S S)))
    (polynomial_velocity_smooth_all (normalizedAxialPoly d (Real.sqrt (dot S S))))
    (fun _ h => prescribed_spin_clock_germ pos inj 0 h) (fun _ h => prescribed_spin_clock_germ pos inj 1 h)
    (fun _ h => actual_state_bracket pos inj (prescribed_spin_actual h)) mem pr endpt
  have inside : meridianStateClosure z⊆prescribedSpinMarks d S T k l := by
    apply closure_minimal _ closed; rintro _ ⟨i,r,p,rfl⟩; exact endpt (vals i r p)
  exact ⟨z,mark,compact.of_isClosed_subset isClosed_closure inside,inside,rad,ax⟩

end
end Ericksen.Plane.CylinderModes
