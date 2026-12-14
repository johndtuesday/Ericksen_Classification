import Ericksen.DevelopedLeafShapes
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- The two unit normals read the mixed shape coefficients, and those
two measurements recover the individual signed shear components. -/
def pairedShapeAt (F J : Chart) (u v P Q : V → ℝ) (d₁ d₂ d₃ : ℝ) (z : V) : Prop :=
  let n:=Real.exp (u z)
  let h:=Real.sqrt d₃*n
  let k:=developedLeafShape (placed F) P Q n z 0 1
  let kh:=developedLeafShape (placed J) P Q h z 0 1
  let U:=Real.exp (-(2*u z+2*v z))*pd 2 P z
  let V₂:=Real.exp (2*v z)*pd 1 Q z
  let unit:=fun (f : V → V) (s : ℝ) => let e:=developedLeafNormal f P Q s z;
    dot e e=1 ∧ dot e (pd 1 f z)=0 ∧ dot e (pd 2 f z)=0
  unit (placed F) n ∧ unit (placed J) h ∧ 2*n*k= -(U+V₂) ∧ 2*h*kh= -(d₁*U+d₂*V₂) ∧
    U=(2*d₂*n*k-2*h*kh)/(d₁-d₂) ∧ V₂=(2*h*kh-2*d₁*n*k)/(d₁-d₂)

/-- Lemma D.1's separation of the mixed shapes for the two actual
Cartesian immersions. Both normals are proved unit and perpendicular
to the leaf before their mixed Hessian measurements are used. -/
theorem developed_pair_shapes {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ}
    (base : J.base.coords=F.base.coords) (p₃ : 0<d₃) (ne : d₁≠d₂)
    (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) :
    ∀ᶠ y in 𝓝 F.base.coords,pairedShapeAt F J u v P Q d₁ d₂ d₃ y := by
  have inside : ∀ᶠ y in 𝓝 F.base.coords,y∈J.source := by rw [←base];exact J.openSource.mem_nhds J.hasBase
  filter_upwards [eventually_eventually_nhds.mpr law,F.openSource.mem_nhds F.hasBase,inside] with z h fi ji
  obtain ⟨u',v',p',q',xp,yq,met⟩:=h.self_of_nhds
  have f:=h.mono fun _ hx S T=>(hx.2.2.2.2.2.2 S T).1
  have j:=h.mono fun _ hx S T=>(hx.2.2.2.2.2.2 S T).2
  let n:=Real.exp (u z)
  let nh:=Real.sqrt d₃*n
  have hn : n≠0:=Real.exp_ne_zero _
  have hh : nh≠0:=mul_ne_zero (Real.sqrt_pos.mpr p₃).ne' hn
  have x:= (developed_leaf_shape_rows (F.smooth.contDiffAt (F.openSource.mem_nhds fi)) (u'.of_le (by decide))
    (v'.of_le (by decide)) (p'.of_le (by decide)) (q'.of_le (by decide)) xp yq f n hn).2.2
  have y:= (developed_leaf_shape_rows (J.smooth.contDiffAt (J.openSource.mem_nhds ji)) (u'.of_le (by decide))
    (v'.of_le (by decide)) (p'.of_le (by decide)) (q'.of_le (by decide)) xp yq j nh hh).2.2
  let k:=developedLeafShape (placed F) P Q n z 0 1
  let kh:=developedLeafShape (placed J) P Q nh z 0 1
  let U:=Real.exp (-(2*u z+2*v z))*pd 2 P z
  let V₂:=Real.exp (2*v z)*pd 1 Q z
  have k₁ : 2*n*k= -(U+V₂) := by simpa only [one_mul] using x
  have k₂ : 2*nh*kh= -(d₁*U+d₂*V₂) := by
    change 2*nh*kh= -(d₁*Real.exp (-(2*u z+2*v z))*pd 2 P z+d₂*Real.exp (2*v z)*pd 1 Q z) at y
    simpa only [U,V₂,mul_assoc] using y
  change _ ∧ _ ∧ 2*n*k= -(U+V₂) ∧ 2*nh*kh= -(d₁*U+d₂*V₂) ∧ U=_ ∧ V₂=_
  refine ⟨?_,?_,k₁,k₂,?_,?_⟩
  · simpa only [Real.sqrt_one,one_mul] using developed_leaf_unit_normal (w:=fun _=>1) zero_lt_one f.self_of_nhds
  · exact developed_leaf_unit_normal (w:=![d₃,d₁,d₂]) p₃ j.self_of_nhds
  · apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
    change U*(d₁-d₂)=2*d₂*n*k-2*nh*kh
    linear_combination k₂-d₂*k₁
  · apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
    change V₂*(d₁-d₂)=2*nh*kh-2*d₁*n*k
    linear_combination d₁*k₁-k₂
end
end Ericksen.OneTwist
