import Ericksen.OrthogonalNetFlatness
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
noncomputable section

/-- The spectral ratio for the second metric weights in the first ruler's
unit frame. The inverse deformation uses reciprocal spatial eigenvalues here. -/
def netRatio (w : V) : ℝ := ((w 1)⁻¹-(w 2)⁻¹)/((w 0)⁻¹-(w 1)⁻¹)

/-- Elimination of two genuinely different sectional-curvature equations
for the same pair of derivatives. -/
theorem net_section_eliminate {a b c L M P : ℝ} (hc : c≠0) (hba : b≠a)
    (euclid : L-M+P=0) (weighted : b*c*L-a*c*M+a*b*P=0) :
    L=a*(c-b)/(c*(b-a))*P ∧ M=L+P := by
  refine ⟨?_,by linarith only [euclid]⟩
  field_simp [hc,sub_ne_zero.mpr hba]
  linear_combination weighted-(a*c)*euclid

/-- The three cyclic sectional multipliers are ρ, −(ρ+1)/ρ, and
−1/(ρ+1). Both denominators are nonzero at every nonzero simple spectrum. -/
theorem net_cyclic_ratios {w : V} (unit : ∀ i,w i≠0) (inj : Function.Injective w) :
    let a:=w 0
    let b:=w 1
    let c:=w 2
    let ρ:=netRatio w
    ρ≠0 ∧ ρ+1≠0 ∧ a*(c-b)/(c*(b-a))=ρ ∧
      b*(a-c)/(a*(c-b))= -(ρ+1)/ρ ∧ c*(b-a)/(b*(a-c))= -1/(ρ+1) := by
  intro a b c ρ
  have na : a≠0:=unit 0
  have nb : b≠0:=unit 1
  have nc : c≠0:=unit 2
  have ba : b-a≠0:=sub_ne_zero.mpr (inj.ne (by decide : (1:Fin 3)≠0))
  have cb : c-b≠0:=sub_ne_zero.mpr (inj.ne (by decide : (2:Fin 3)≠1))
  have ac : a-c≠0:=sub_ne_zero.mpr (inj.ne (by decide : (0:Fin 3)≠2))
  have diff : a⁻¹-b⁻¹≠0:=sub_ne_zero.mpr (inv_injective.ne (inj.ne (by decide : (0:Fin 3)≠1)))
  have ratio : ρ=a*(c-b)/(c*(b-a)) := by
    change (b⁻¹-c⁻¹)/(a⁻¹-b⁻¹)=_
    apply (div_eq_iff diff).mpr
    field_simp [na,nb,nc,ba];ring
  have shift : ρ+1=b*(c-a)/(c*(b-a)) := by rw [ratio];field_simp [nc,ba];ring
  have nz : ρ≠0:=ratio ▸ div_ne_zero (mul_ne_zero na cb) (mul_ne_zero nc ba)
  have ca := neg_ne_zero.mpr ac
  have ca' : c-a≠0:=by simpa only [neg_sub] using ca
  have ns : ρ+1≠0:=shift ▸ div_ne_zero (mul_ne_zero nb ca') (mul_ne_zero nc ba)
  refine ⟨nz,ns,ratio.symm,?_,?_⟩
  · apply (eq_div_iff nz).mpr
    rw [shift,ratio];field_simp [na,nb,nc,cb,ba];ring
  · apply (eq_div_iff ns).mpr
    rw [shift];field_simp [na,nb,nc,ba,ac];ring

/-- Explicit six-by-three physical first-order table, in the row order
p,r,q,u,s,v. The free readings are D₂v, D₃r, and D₃u. -/
def netPhysicalTable (ρ : ℝ) (B : Vec 6) (Z : V) : Fin 6 → V :=
  let p:=B 0;let r:=B 1;let q:=B 2;let u:=B 3;let s:=B 4;let v:=B 5
  ![![v*(p+q),Z 1+2*p*r-p*s-r*q-q*s,-p^2-u*v/ρ],
    ![-u*(r+s),r^2-(ρ+1)*u*v/ρ,Z 1],
    ![Z 2+p*(u+v)-2*q*u+q*v,-s*(p+q),q^2-r*s/(ρ+1)],
    ![-u^2+ρ*r*s/(ρ+1),r*(u+v),Z 2],
    ![Z 0-r*(u+v)-u*s+2*s*v,-s^2+(ρ+1)*p*q,q*(r+s)],
    ![v^2+ρ*p*q,Z 0,-p*(u+v)]]
end
end Ericksen.OneTwist
