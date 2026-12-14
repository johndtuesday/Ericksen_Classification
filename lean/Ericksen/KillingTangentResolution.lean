import Ericksen.PrincipalPhysicalWork
import Ericksen.KillingTangentRelations
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The velocity components dual to the normalized direction fields in (F.1). -/
def normalizedNetSpeed (L : Fin 3 → V → ℝ) (X : V → V) (A C : ℝ) (y : V) : V :=
  fun i=>netDirectionScales A C i * netSpeed L X i y

/-- The normalized frame resolves the derivative of any scalar along X. -/
theorem normalized_speed_resolution (L : Fin 3 → V → ℝ) (X : V → V) (A C : ℝ)
    (na : A≠0) (nc : C≠0) (y : V) (g : V → ℝ) :
    (∑ i,normalizedNetSpeed L X A C y i * along (normalizedNetField L A C i) g y)=along X g y := by
  rw [net_along_speed_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : netDirectionScales A C i≠0 := by fin_cases i;exact na;exact nc;exact one_ne_zero
  simp only [normalizedNetSpeed,normalizedNetField,netD,along,map_smul,smul_eq_mul]
  field_simp [h]
  ring

/-- A linear functional vanishing on a nonzero tangent in a two-plane
also vanishes on any parallel pair, with the first pivot nonzero. -/
theorem tangent_two_component_row {a b x y m l : ℝ} (pivot : a≠0)
    (live : x≠0 ∨ y≠0) (cross : b*x-a*y=0) (work : x*m+y*l=0) : a*m+b*l=0 := by
  have hx : x≠0 := by
    intro z
    rw [z,mul_zero,zero_sub,neg_eq_zero] at cross
    exact (live.resolve_left (not_not_intro z)) ((mul_eq_zero.mp cross).resolve_left pivot)
  have eq : x*(a*m+b*l)=0 := by linear_combination a*work+l*cross
  exact (mul_eq_zero.mp eq).resolve_left hx

/-- The lapse relation and one zero velocity component specify the tangent
line, simultaneously for the six rows of the evolution table. -/
theorem tangent_rows_of_velocity (n : Fin 3) (B : Vec 6) (Z c : V)
    (nz : ∀ k,B k≠0) (live : c≠0) (normal : c n=0)
    (lapse : (![B 4*c 1-B 2*c 2,B 5*c 0-B 0*c 2,B 3*c 0-B 1*c 1] : V) n=0)
    (work : ∀ k,∑ i,c i*netNormalizedTable B Z k i=0) : tangentKillingRows n B Z := by
  intro k
  let M:=netNormalizedTable B Z k
  have row : c 0*M 0+c 1*M 1+c 2*M 2=0 := by simpa only [Fin.sum_univ_three] using work k
  rw [Fin.sum_univ_three]
  fin_cases n
  · change c 0=0 at normal
    change 0*M 0+B 2*M 1+B 4*M 2=0
    rw [zero_mul,zero_add]
    rw [normal,zero_mul,zero_add] at row
    apply tangent_two_component_row (nz 2) _ lapse row
    by_contra! dead
    apply live
    funext i;fin_cases i;exact normal;exact dead.1;exact dead.2
  · change c 1=0 at normal
    change B 0*M 0+0*M 1+B 5*M 2=0
    rw [zero_mul,add_zero]
    rw [normal,zero_mul,add_zero] at row
    apply tangent_two_component_row (nz 0) _ lapse row
    by_contra! dead
    apply live
    funext i;fin_cases i;exact dead.1;exact normal;exact dead.2
  · change c 2=0 at normal
    change B 1*M 0+B 3*M 1+0*M 2=0
    rw [zero_mul,add_zero]
    rw [normal,zero_mul,add_zero] at row
    apply tangent_two_component_row (nz 1) _ lapse row
    by_contra! dead
    apply live
    funext i;fin_cases i;exact dead.1;exact dead.2;exact normal

/-- The two-metric Killing equation makes every normalized bend a first integral. -/
theorem physical_killing_bend_invariants {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (A C : ℝ) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 0 y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ k,along X (normalizedNetBends L A C k) y=0 := by
  filter_upwards [physical_similarity_work_invariant inj net law,net.2.2.2] with y invariant data
  intro k
  have h (i j) : along X (netD L i (L j)) y=0 := by simpa using (invariant i j).1
  have raw : along X (fun t=>netBends L t k) y=0 := by
    have neg (i j) : along X (fun t=> -netD L i (L j) t) y=0 := by
      simpa only [along,fderiv_neg,ContinuousLinearMap.neg_apply,neg_eq_zero] using h i j
    fin_cases k
    exact h 2 1
    exact neg 1 2
    exact neg 2 0
    exact h 0 2
    exact h 1 0
    exact neg 0 1
  change fderiv ℝ (fun t=>netBends L t k / netBendScales A C k) y (X y)=0
  simp only [div_eq_mul_inv,fderiv_mul_const ((net_bends_smooth data.1 k).differentiableAt (by decide)),ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _ * along X (fun t=>netBends L t k) y=0
  rw [raw,mul_zero]

/-- Vanishing normal velocity and constant normal log length give the
measured two-component lapse relation, including the middle label's sign. -/
theorem tangent_normal_lapse_relation (L : Fin 3 → V → ℝ) (X : V → V) {A C : ℝ}
    (na : A≠0) (nc : C≠0) (y : V) (n : Fin 3)
    (normal : normalizedNetSpeed L X A C y n=0) (zero : along X (L n) y=0) :
    let B:=fun k=>normalizedNetBends L A C k y
    let c:=normalizedNetSpeed L X A C y
    (![B 4*c 1-B 2*c 2,B 5*c 0-B 0*c 2,B 3*c 0-B 1*c 1] : V) n=0 := by
  intro B c
  have row := (normalized_speed_resolution L X A C na nc y (L n)).trans zero
  rw [Fin.sum_univ_three] at row
  have units (i j) : along (normalizedNetField L A C i) (L j) y =
      (netDirectionScales A C i)⁻¹ * netD L i (L j) y := by
    simp [normalizedNetField,netD,along]
  simp_rw [units] at row
  change c 0*_+c 1*_+c 2*_=0 at row
  fin_cases n
  · change c 0=0 at normal
    rw [normal,zero_mul,zero_add] at row
    change netD L 1 (L 0) y/C*c 1-(-netD L 2 (L 0) y/1)*c 2=0
    change c 1*(C⁻¹*_)+c 2*((1:ℝ)⁻¹*_)=0 at row
    simpa only [div_eq_mul_inv,inv_one,mul_one,one_mul,neg_mul,sub_neg_eq_add,mul_comm,mul_left_comm,mul_assoc] using row
  · change c 1=0 at normal
    rw [normal,zero_mul,add_zero] at row
    change (-netD L 0 (L 1) y/A)*c 0-(netD L 2 (L 1) y/1)*c 2=0
    change c 0*(A⁻¹*netD L 0 (L 1) y)+c 2*((1:ℝ)⁻¹*netD L 2 (L 1) y)=0 at row
    simp only [div_eq_mul_inv,inv_one,mul_one,one_mul] at *
    linear_combination -row
  · change c 2=0 at normal
    rw [normal,zero_mul,add_zero] at row
    change netD L 0 (L 2) y/A*c 0-(-netD L 1 (L 2) y/C)*c 1=0
    change c 0*(A⁻¹*netD L 0 (L 2) y)+c 1*(C⁻¹*netD L 1 (L 2) y)=0 at row
    simp only [div_eq_mul_inv];linear_combination row
end
end Ericksen.OneTwist
