import Ericksen.NormalizedNetBrackets
import Ericksen.NetBendConnection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The three measured auxiliary derivatives a,b,c of the normalized net. -/
def netAuxiliary (e : Fin 3 → V → V) (B : Fin 6 → V → ℝ) (y : V) : V :=
  ![along (e 1) (B 5) y,along (e 2) (B 1) y,along (e 2) (B 3) y]

/-- The compatibility cubic (F.2), with all three auxiliary derivatives
and the six bends in their original signs and order. -/
def netCubic (B : Vec 6) (Z : V) : ℝ :=
  (B 0+B 2)*Z 0+(B 3+B 5)*Z 1+(B 1+B 4)*Z 2+
    (B 0-2*B 2)*(B 1+B 4)*(B 3+B 5)+3*B 2*B 4*B 5

/-- The Leibniz rule for the derivative of a product in a frame direction. -/
theorem net_rate_mul (e : V → V) {f g : V → ℝ} {y : V} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
    along e (fun t=>f t*g t) y=along e f y*g y+f y*along e g y := by
  unfold along;rw [fderiv_mul df dg];simp;ring

/-- The additive rule for the derivative of a sum in a frame direction. -/
theorem net_rate_add (e : V → V) {f g : V → ℝ} {y : V} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
    along e (fun t=>f t+g t) y=along e f y+along e g y := by unfold along;rw [fderiv_add df dg];rfl

/-- The subtractive rule for the derivative of a difference in a frame direction. -/
theorem net_rate_sub (e : V → V) {f g : V → ℝ} {y : V} (df : DifferentiableAt ℝ f y) (dg : DifferentiableAt ℝ g y) :
    along e (fun t=>f t-g t) y=along e f y-along e g y := by unfold along;rw [fderiv_sub df dg];rfl

/-- The seven entries of (F.1) used by the two mixed derivatives. These
same seven formulas apply in the unscaled chart for every spectral ratio. -/
abbrev netCubicSlot (i : Fin 3) (k : Fin 6) : Prop :=
  (i=1 ∧ k=3) ∨ (i=1 ∧ k=2) ∨ (i=0 ∧ k=2) ∨ (i=0 ∧ k=4) ∨
  (i=0 ∧ k=0) ∨ (i=1 ∧ k=0) ∨ (i=2 ∧ k=5)

/-- The seven entries needed by the compatibility proof agree identically
between the physical and normalized tables, including the expanded L,M,N. -/
theorem net_cubic_slot_agreement (ρ : ℝ) (B : Vec 6) (Z : V) {i : Fin 3} {k : Fin 6} (slot : netCubicSlot i k) :
    netPhysicalTable ρ B Z k i=netNormalizedTable B Z k i := by
  have six0 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 0=a := rfl
  have six1 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 1=b := rfl
  have six2 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 2=c := rfl
  have six3 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 3=d := rfl
  have six4 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 4=e := rfl
  have six5 (a b c d e f : V) : (![a,b,c,d,e,f] : Fin 6 → V) 5=f := rfl
  have three0 (a b c : ℝ) : (![a,b,c] : V) 0=a := rfl
  have three1 (a b c : ℝ) : (![a,b,c] : V) 1=b := rfl
  have three2 (a b c : ℝ) : (![a,b,c] : V) 2=c := rfl
  rcases slot with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [netPhysicalTable,netNormalizedTable,six0,six1,six2,six3,six4,six5,three0,three1,three2] <;> ring

/-- The two independent evaluations of E₂c on p. 95 coincide. Smoothness
is local. Only the first two cyclic bracket equations and seven entries of (F.1) on a
neighborhood enter the comparison. -/
theorem net_cubic_mixed_derivatives {e : Fin 3 → V → V} {B : Fin 6 → V → ℝ} {y : V}
    (se : ∀ i,ContDiffAt ℝ ∞ (e i) y) (sb : ∀ k,ContDiffAt ℝ ∞ (B k) y)
    (tab : ∀ᶠ t in 𝓝 y,∀ i k,netCubicSlot i k → along (e i) (B k) t=netNormalizedTable (fun j=>B j t) (netAuxiliary e B t) k i)
    (br01 : bracket (e 0) (e 1) y=B 4 y • e 0 y+B 5 y • e 1 y)
    (br12 : bracket (e 1) (e 2) y=B 0 y • e 1 y+B 1 y • e 2 y) :
    let Z:=netAuxiliary e B
    let first:=Z y 1*(B 3 y+B 5 y)+2*B 1 y*Z y 2
    along (e 1) (fun t=>Z t 2) y=first ∧
      along (e 1) (fun t=>Z t 2) y=first-2*netCubic (fun k=>B k y) (Z y) := by
  let z:=netAuxiliary e B
  let C:=fun t=>z t 2
  have smC : DifferentiableAt ℝ C y:=
    (((sb 3).fderiv_right (m:=∞) (by simp)).clm_apply (se 2)).differentiableAt (by decide)
  have db (k : Fin 6) := (sb k).differentiableAt (by decide)
  have transfer (i : Fin 3) {g h : V → ℝ} (eq : g =ᶠ[𝓝 y] h) : along (e i) g y=along (e i) h y :=
    DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) _
  have ru : along (e 1) (B 3) =ᶠ[𝓝 y] fun t=>B 1 t*(B 3 t+B 5 t):=tab.mono fun t h=>h 1 3 (by decide)
  have rq : along (e 1) (B 2) =ᶠ[𝓝 y] fun t=> -(B 4 t*(B 0 t+B 2 t)):=by
    filter_upwards [tab] with t h;exact (h 1 2 (by decide)).trans (neg_mul ..)
  have sq : along (e 0) (B 2) =ᶠ[𝓝 y] fun t=>C t+(B 0 t-2*B 2 t)*(B 3 t+B 5 t)+3*B 2 t*B 5 t:=tab.mono fun t h=>h 0 2 (by decide)
  have zero (i : Fin 3) (k : ℝ) : along (e i) (fun _=>k) y=0:=by simp [along]
  have neg (i : Fin 3) (g : V → ℝ) : along (e i) (fun t=> -g t) y= -along (e i) g y:=by simp [along,fderiv_neg]
  have left:=commutes_on_scalar (e 1) (e 2) (B 3) y ((sb 3).of_le (by decide)) ((se 1).differentiableAt (by decide)) ((se 2).differentiableAt (by decide))
  have right:=commutes_on_scalar (e 0) (e 1) (B 2) y ((sb 2).of_le (by decide)) ((se 0).differentiableAt (by decide)) ((se 1).differentiableAt (by decide))
  rw [br12,map_add,map_smul,map_smul] at left
  rw [br01,map_add,map_smul,map_smul] at right
  change along (e 1) C y-along (e 2) (along (e 1) (B 3)) y=B 0 y*along (e 1) (B 3) y+B 1 y*along (e 2) (B 3) y at left
  change along (e 0) (along (e 1) (B 2)) y-along (e 1) (along (e 0) (B 2)) y=B 4 y*along (e 0) (B 2) y+B 5 y*along (e 1) (B 2) y at right
  rw [transfer 2 ru] at left
  rw [transfer 0 rq,transfer 1 sq] at right
  simp (disch := fun_prop) only [neg,net_rate_mul,net_rate_add,net_rate_sub,zero] at left right
  have h:=tab.self_of_nhds
  let a:=z y 0;let b:=z y 1;let c:=z y 2
  have a0 : along (e 0) (B 4) y=a-3*B 1 y*B 5 y+3*B 5 y*(B 1 y+B 4 y)-(B 3 y+B 5 y)*(B 1 y+B 4 y):=h 0 4 (by decide)
  have p0 : along (e 0) (B 0) y=B 5 y*(B 0 y+B 2 y):=h 0 0 (by decide)
  have p1 : along (e 1) (B 0) y=b+3*B 0 y*B 1 y-(B 0 y+B 2 y)*(B 1 y+B 4 y):=h 1 0 (by decide)
  have v2 : along (e 2) (B 5) y= -B 0 y*(B 3 y+B 5 y):=h 2 5 (by decide)
  have uc : along (e 2) (B 3) y=c:=rfl
  have rb : along (e 2) (B 1) y=b:=rfl
  have va : along (e 1) (B 5) y=a:=rfl
  rw [ru.self_of_nhds,v2,uc,rb] at left
  rw [a0,p0,p1] at right
  simp only [ru.self_of_nhds,rq.self_of_nhds,sq.self_of_nhds,va] at right
  change along (e 1) C y=b*(B 3 y+B 5 y)+2*B 1 y*c ∧
    along (e 1) C y=b*(B 3 y+B 5 y)+2*B 1 y*c-2*netCubic (fun k=>B k y) (z y)
  constructor
  · linear_combination left
  · unfold netCubic
    linear_combination -right
end
end Ericksen.OneTwist
