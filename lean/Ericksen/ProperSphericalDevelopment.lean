import Ericksen.SphericalSpinFrame

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The inverse chart has an injective Cartesian derivative at every target point. -/
theorem inverse_coord_derivative_injective (c : Chart) {y : V} (mem : y∈c.target) :
    Function.Injective (fderiv ℝ (inverseCoord c) y) := by
  let f:=inverseCoord c
  have back : placed c ∘ f =ᶠ[𝓝 y] id := Filter.mem_of_superset (c.openTarget.mem_nhds mem) fun z hz =>
    congrArg Current.coords (c.rightInv _ hz)
  have J := back.fderiv_eq (𝕜:=ℝ)
  have dp : DifferentiableAt ℝ (placed c) (f y) := (c.smooth.contDiffAt (c.openSource.mem_nhds (c.inverseMapsTo _ mem))).differentiableAt (by decide)
  have df : DifferentiableAt ℝ f y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).differentiableAt (by decide)
  rw [fderiv_comp y dp df,fderiv_id] at J
  intro v w h
  have eq (t : V) := DFunLike.congr_fun J t
  exact (eq v).symm.trans ((congrArg (fderiv ℝ (placed c) (f y)) h).trans (eq w))

/-- The affine Killing data for two centered source rotations have the ordinary
axial cross product bracket, with the sign dictated by the vector-field convention. -/
theorem centered_rotation_bracket (C a b : V) :
    (KillingData.commutator (a,-crossProduct a C) (b,-crossProduct b C)) =
    (crossProduct b a,-crossProduct (crossProduct b a) C) := by
  refine Prod.ext rfl ?_
  change crossProduct b (-crossProduct a C)-crossProduct a (-crossProduct b C)=_
  rw [map_neg,map_neg,leibniz_cross b a C]; abel

/-- The three Cartesian infinitesimal rotations develop on one physical
neighborhood under invariance by proper rotations alone. Their reference
generators satisfy all three cyclic commutator equations. -/
theorem proper_spherical_triple {c : Chart} {z C : V}
    (action : inverseRulerAction c z (fun φ => φ.Q.det=1 ∧ φ.act C=C)) :
    ∃ (P R S : KillingData), S.commutator R=P ∧ P.commutator S=R ∧ R.commutator P=S ∧
      ∀ᶠ y in 𝓝 z,∀ i : Fin 3, fderiv ℝ (inverseCoord c) y (crossProduct (basisVector i) (y-C))=
        (![P,R,S] i).field (inverseCoord c y) := by
  obtain ⟨U,op,hz,sub,law⟩:=action
  have each (a : V) := develop_inverse_metric_flow op sub hz law (sphereRotation C a)
    (fun t => ⟨rotation_det _ _,(flowMotion_act _ t C).trans (fixed_rotation_center _ C
      (by rw [sphere_rotation_field,sub_self,map_zero]) t)⟩)
  choose K dev using each
  let rot (a : V) : KillingData:=(a,-crossProduct a C)
  have push (a : V) : ∀ᶠ y in 𝓝 z, fderiv ℝ (inverseCoord c) y ((rot a).field y)=(K a).field (inverseCoord c y) :=by
    exact (dev a).mono fun y h => by simpa only [sphereRotation,KillingData.generator_field] using h
  have br (a b : V) := inverse_killing_bracket (sub hz) (push a) (push b)
    (A:=rot a) (B:=rot b) (H:=K (crossProduct b a)) (by
      simpa only [rot,centered_rotation_bracket] using push (crossProduct b a))
  refine ⟨K (basisVector 0),K (basisVector 1),K (basisVector 2),
    by simpa only [basis_cyclic_products.1] using br (basisVector 2) (basisVector 1),
    by simpa only [basis_cyclic_products.2.1] using br (basisVector 0) (basisVector 2),
    by simpa only [basis_cyclic_products.2.2] using br (basisVector 1) (basisVector 0),?_⟩
  filter_upwards [dev (basisVector 0),dev (basisVector 1),dev (basisVector 2)] with y a b d i
  fin_cases i <;> simp only [sphere_rotation_field] at a b d <;> assumption

/-- The three canonical rotation velocities all vanish only at the center. -/
theorem zero_basis_rotations {v : V} (h : ∀ i : Fin 3,crossProduct (basisVector i) v=0) : v=0 := by
  have a:=congrFun (h 0) 1
  have b:=congrFun (h 0) 2
  have c:=congrFun (h 1) 2
  ext i; fin_cases i <;> simp (config := {decide := true}) [cross_apply,basisVector] at * <;> linarith
end
end Ericksen.Variable
