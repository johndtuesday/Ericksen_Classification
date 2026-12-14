import Ericksen.CylindricalOrbitLabels
import Ericksen.PlanarOrbitAffineReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Marked signed area and two motion parameters. The first column measures
area, and the last two are the parameters of the two original Killing fields. -/
def orbitLabelJet (P R : KillingData) (z : V) (L : V→V) : Prop :=
  L z=0 ∧ ContDiffAt ℝ ∞ L z ∧ ∀ᶠ y in 𝓝 z,let a:=P.field y;let b:=R.field y;let n:=crossProduct a b
    fderiv ℝ L y a=basisVector 1 ∧ fderiv ℝ L y b=basisVector 2 ∧ fderiv ℝ L y n=dot n n • basisVector 0

/-- The two explicit local reconstructions of Euclidean particles from signed
area and motion parameters. The radius and both angular and axial origins are
fixed at the mark, with the full signed rate determinant in the radial law. -/
def orbitReconstruction (P R : KillingData) (z : V) (L : V→V) : Prop :=
  (P.1=0 ∧ R.1=0 ∧ ∀ᶠ y in 𝓝 z, let n:=crossProduct P.2 R.2
    y=z+(L y 0/dot n n) • n+L y 1 • P.2+L y 2 • R.2) ∨
  ∃ (g : Motion) (r k d a b : ℝ),0<r ∧ g.Q.det=1 ∧ k*b-d*a≠0 ∧ g.act (cyl r 0 0)=z ∧ ∀ᶠ y in 𝓝 z,
    let t:=r^2+2*L y 0/(k*b-d*a)
    0<t ∧ y=g.act (cyl (Real.sqrt t) (k*L y 1+d*L y 2) (a*L y 1+b*L y 2))

/-- For arbitrary independent translations the marked plane coordinate
chart uses signed volume height and the two original translation parameters. -/
theorem plane_orbit_coordinates {P R : KillingData} (z : V) (p : P.1=0) (q : R.1=0)
    (ind : crossProduct (P.field z) (R.field z)≠0) :
    ∃ L : V→V,orbitLabelJet P R z L ∧ orbitReconstruction P R z L := by
  let n:=crossProduct P.2 R.2
  have pf (y : V) : P.field y=P.2:=by simp [KillingData.field,p]
  have rf (y : V) : R.field y=R.2:=by simp [KillingData.field,q]
  have nz : n≠0:=by simpa only [pf,rf] using ind
  have nn : dot n n≠0:=fun h=>nz (dotProduct_self_eq_zero.mp h)
  let M : Mat:=Matrix.transpose (![n,P.2,R.2] : Mat)
  have um : IsUnit M.det:=isUnit_iff_ne_zero.mpr (by
    rw [show M=Matrix.transpose (![n,P.2,R.2] : Mat) from rfl,det_transpose,←triple_product_eq_det];exact nn)
  have get (v : V) : M.mulVec v=v 0 • n+v 1 • P.2+v 2 • R.2:=by ext i;simp [M,mulVec,dotProduct,Fin.sum_univ_three];ring
  let J:=Cartesian.linear M⁻¹
  have inv (v : V) : J (M.mulVec v)=v:=by rw [show J=Cartesian.linear M⁻¹ from rfl,Cartesian.linear_apply,mulVec_mulVec,nonsing_inv_mul M um,one_mulVec]
  have jc (i : Fin 3) : J ((![n,P.2,R.2] : Fin 3→V) i)=basisVector i:=by
    have h:=inv (basisVector i)
    rw [get] at h
    fin_cases i <;> simpa (config:={decide:=true}) [basisVector] using h
  let S : V→L[ℝ]V:=ContinuousLinearMap.pi (fun i : Fin 3=>(if i=0 then dot n n else (1:ℝ)) • (ContinuousLinearMap.proj i : V→L[ℝ]ℝ))
  let L:=fun y:V=>S (J (y-z))
  have entry (y : V) (i : Fin 3) : L y i=(if i=0 then dot n n else 1)*J (y-z) i:=rfl
  have d (y : V) : HasFDerivAt L (S.comp J) y:=by
    simpa only [ContinuousLinearMap.comp_id] using S.hasFDerivAt.comp y (J.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z))
  have jet (i : Fin 3) : S (basisVector i)=(if i=0 then dot n n else (1:ℝ)) • (basisVector i : V):=by
    ext j;change (if j=0 then dot n n else 1)*basisVector i j=_;by_cases e:j=i <;> simp [basisVector,e]
  refine ⟨L,⟨by simp [L],S.contDiff.contDiffAt.comp z (J.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)),
    Filter.Eventually.of_forall fun y=>?_⟩,Or.inl ⟨p,q,Filter.Eventually.of_forall fun y=>?_⟩⟩
  · dsimp only;rw [pf,rf,(d y).fderiv]
    have c0:=jc 0;have c1:=jc 1;have c2:=jc 2
    change J n=_ at c0;change J P.2=_ at c1;change J R.2=_ at c2
    simp (config:={decide:=true}) only [ContinuousLinearMap.comp_apply,c0,c1,c2,jet,if_true,if_false,one_smul,show crossProduct P.2 R.2=n from rfl]
  · have h : M.mulVec (J (y-z))=y-z:=by rw [show J=Cartesian.linear M⁻¹ from rfl,Cartesian.linear_apply,mulVec_mulVec,mul_nonsing_inv M um,one_mulVec]
    rw [get] at h
    change y=z+(L y 0/dot n n) • n+L y 1 • P.2+L y 2 • R.2
    simp (config:={decide:=true}) only [entry,if_true,if_false,one_mul,mul_div_cancel_left₀ _ nn]
    rw [add_assoc z,add_assoc z,h];abel
end
end Ericksen.Variable
