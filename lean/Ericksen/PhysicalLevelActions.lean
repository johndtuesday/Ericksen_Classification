import Ericksen.PhysicalSimpleNormalSymmetries
import Ericksen.CommutingCylinderPair
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
noncomputable section

/-- On the same open region every individual metric symmetry has a unique
reference-space rigid representative near each permitted pair of endpoints. -/
theorem inverse_ruler_action_transfer {c : Chart} {z : V} {G : Motion → Prop} (action : inverseRulerAction c z G) :
    ∃ U : Set V, IsOpen U ∧ z ∈ U ∧ U ⊆ c.target ∧ ∀ φ : Motion, G φ →
      ∀ x ∈ U, φ.act x ∈ U → ∃! ψ : Motion, inverseCoord c ∘ φ.act ∘ placed c =ᶠ[𝓝 (inverseCoord c x)] ψ.act := by
  obtain ⟨U,op,hz,sub,act⟩ := action
  refine ⟨U,op,hz,sub,?_⟩
  intro φ hf x hx hy
  have near := Filter.Eventually.and (p := fun y => y ∈ U) (q := fun y => φ.act y ∈ U)
    (op.mem_nhds hx) ((φ.act_deriv x).continuousAt.eventually (op.mem_nhds hy))
  obtain ⟨ψ,eq,_⟩ := inverse_motion_of_preserved_metric φ (sub hx) (sub hy)
    (near.mono fun y h => act φ hf y h.1 h.2)
  exact ⟨ψ,eq,fun _ other => rigid_motion_germ_unique (other.symm.trans eq)⟩

/-- Equality of two reference Killing fields pulled back by the actual inverse
placement on a current germ determines both global pairs of Euclidean coefficients. -/
theorem inverse_killing_germ_unique {c : Chart} {x : V} (hx : x ∈ c.target) {A B : KillingData}
    (eq : ∀ᶠ y in 𝓝 x, A.field (inverseCoord c y) = B.field (inverseCoord c y)) : A = B := by
  let f := inverseCoord c
  let l := placed c
  have ho := c.inverseMapsTo _ hx
  have back : l (f x) = x := congrArg Current.coords (c.rightInv _ hx)
  have lim : Tendsto l (𝓝 (f x)) (𝓝 x) := by
    simpa only [back] using (show ContinuousAt l (f x) from (c.smooth.contDiffAt (c.openSource.mem_nhds ho)).continuousAt).tendsto
  apply killing_data_from_germ (x := f x)
  filter_upwards [lim.eventually eq,c.openSource.mem_nhds ho] with y h hy
  have inv : f (l y) = y := congrArg Material.coords (c.leftInv _ hy)
  change A.field (f (l y)) = B.field (f (l y)) at h
  simpa only [inv] using h

/-- The developed map on infinitesimal current motions respects every bracket
for which the three pushforward germs have been determined. -/
theorem inverse_killing_bracket {c : Chart} {x : V} (hx : x ∈ c.target)
    {A B P Q H : KillingData}
    (a : ∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y (A.field y) = P.field (inverseCoord c y))
    (b : ∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y (B.field y) = Q.field (inverseCoord c y))
    (h : ∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y ((A.commutator B).field y) = H.field (inverseCoord c y)) :
    P.commutator Q = H := by
  apply inverse_killing_germ_unique hx
  filter_upwards [eventually_eventually_nhds.mpr a,eventually_eventually_nhds.mpr b,h,c.openTarget.mem_nhds hx]
    with y ha hb comm hy
  have sf : ContDiffAt ℝ 2 (inverseCoord c) y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).of_le (by decide)
  have eq := bracket_of_related_fields (inverseCoord c) A.field B.field P.field Q.field y sf
    (A.field_derivative _).differentiableAt (B.field_derivative _).differentiableAt
    (P.field_derivative _).differentiableAt (Q.field_derivative _).differentiableAt ha hb
  rw [KillingData.commutator_field] at comm ⊢
  exact eq.trans comm

/-- Every centered rotation on a spherical spectral germ develops to a unique
reference Killing field. Its finite flow intertwines for jointly varying times and
particles. The developed fields satisfy the same rotational commutator relations. -/
theorem inverse_spherical_rotation_algebra {c : Chart} {x C : V}
    (action : inverseRulerAction c x (fun φ => φ.act C = C)) :
    ∃ L : V → KillingData,
      (∀ a : V, ∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y (crossProduct a (y-C)) = (L a).field (inverseCoord c y)) ∧
      (∀ a : V, ∀ᶠ q : V × ℝ in 𝓝 (x,0),
        inverseCoord c (act (sphereRotation C a) q.2 q.1) = act (L a).generator q.2 (inverseCoord c q.1)) ∧
      (∀ a b : V, (L a).commutator (L b) = L (crossProduct b a)) ∧
      (∀ a (B : KillingData), (∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y (crossProduct a (y-C)) = B.field (inverseCoord c y)) → B = L a) := by
  classical
  obtain ⟨U,op,hx,sub,law⟩ := action
  have each (a : V) := develop_inverse_metric_flow op sub hx law (sphereRotation C a)
    (fun t => (flowMotion_act (sphereRotation C a) t C).trans (fixed_rotation_center _ C (by rw [sphere_rotation_field,sub_self,map_zero]) t))
  choose L rel using each
  have developed (a : V) : ∀ᶠ y in 𝓝 x, fderiv ℝ (inverseCoord c) y (crossProduct a (y-C)) = (L a).field (inverseCoord c y) :=
    by simpa only [sphere_rotation_field] using rel a
  refine ⟨L,developed,?_,?_,?_⟩
  · intro a
    apply physical_flow_match
    filter_upwards [rel a,c.openTarget.mem_nhds (sub hx)] with y h hy
    exact ⟨(c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by decide),
      by simpa only [KillingData.generator_field] using h⟩
  · intro a b
    let rot : V → KillingData := fun v => (v,-crossProduct v C)
    have rep (v y : V) : (rot v).field y = crossProduct v (y-C) := by change crossProduct v y + -crossProduct v C = crossProduct v (y-C); rw [map_sub,sub_eq_add_neg]
    have comm : (rot a).commutator (rot b) = rot (crossProduct b a) := by
      apply Prod.ext
      · rfl
      · change crossProduct b (-crossProduct a C) - crossProduct a (-crossProduct b C) = -crossProduct (crossProduct b a) C
        rw [map_neg,map_neg,leibniz_cross b a C]; abel
    apply inverse_killing_bracket (A := rot a) (B := rot b) (sub hx)
    · simpa only [rep] using developed a
    · simpa only [rep] using developed b
    · simpa only [comm,rep] using developed (crossProduct b a)
  · intro a B law
    exact inverse_killing_germ_unique (sub hx) ((law.and (developed a)).mono fun _ h => h.1.symm.trans h.2)
end
end Ericksen.Variable
