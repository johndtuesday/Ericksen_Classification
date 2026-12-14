import Ericksen.PrincipalWorkDirections
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The six works in the order (a,b,c,d,e,f) of the manuscript. -/
def netOrderedWorks (L : Fin 3 → V → ℝ) (X : V → V) (y : V) : Vec 6 :=
  let u:=fun i j=>netSimilarityWork L X i j y
  ![u 0 1,u 0 2,u 1 0,u 1 2,u 2 0,u 2 1]

/-- Lambda is formed from the inverse weights of the second ruler. -/
def netWorkLambda (t : V) := (t 1-t 2)/(t 0-t 2)

/-- First polynomial work field in (S3), for fixed distinct inverse weights. -/
def netFirstWorkField (lam : ℝ) (u : Vec 6) : Vec 6 :=
  let j:=1-lam
  let k:=lam/j
  ![k*u 4*u 5,-lam*u 2*u 3,-u 4*u 3+u 4*u 5/j,u 1*u 2,j*u 2*u 3-u 2*u 5,u 0*u 4]

/-- Second polynomial work field in (S3), in the same frame and label order. -/
def netSecondWorkField (lam : ℝ) (u : Vec 6) : Vec 6 :=
  let j:=1-lam
  let k:=lam/j
  ![-u 1*u 5-k*u 4*u 5,u 0*u 3,-u 4*u 5/j,-u 0*u 1/lam,u 2*u 5,-u 0*(u 1+k*u 4)/k]

/-- The complements and quotient in the printed fields are well-defined
for every simple spectrum; ordering is unnecessary for the equations. -/
theorem net_work_gaps {t : V} (inj : Function.Injective t) :
    let lam:=netWorkLambda t
    lam≠0 ∧ 1-lam≠0 ∧ lam/(1-lam)≠0 ∧
      1-lam=(t 0-t 1)/(t 0-t 2) ∧ lam/(1-lam)=(t 1-t 2)/(t 0-t 1) := by
  intro q
  have g (i j : Fin 3) (h : i≠j) := sub_ne_zero.mpr (inj.ne h)
  have h01:=g 0 1 (by decide)
  have h02:=g 0 2 (by decide)
  have h12:=g 1 2 (by decide)
  have comp : 1-q=(t 0-t 1)/(t 0-t 2) := by
    dsimp [q,netWorkLambda]; field_simp
  have n₁ : q≠0:=div_ne_zero h12 h02
  have n₂ : 1-q≠0:=comp ▸ div_ne_zero h01 h02
  refine ⟨n₁,n₂,div_ne_zero n₁ n₂,comp,?_⟩
  rw [comp];dsimp [q,netWorkLambda];field_simp

/-- Both printed autonomous work equations (S3) on the physical
neighborhood. The argument uses the flat pencil rows and Xu=0 and does
not require nonzero speeds or nonzero bends. -/
theorem physical_autonomous_work_system {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ b : Fin 6,
      along (netComponentField X 0) (fun t=>netOrderedWorks L X t b) y =
        netFirstWorkField (netWorkLambda d) (netOrderedWorks L X y) b ∧
      along (netComponentField X 1) (fun t=>netOrderedWorks L X t b) y =
        netSecondWorkField (netWorkLambda d) (netOrderedWorks L X y) b := by
  filter_upwards [physical_work_directions pos inj net law] with y dirs
  let q:=netWorkLambda d
  let u:=fun i j=>netSimilarityWork L X i j y
  let A:=fun i a b=>along (netComponentField X i) (netSimilarityWork L X a b) y
  have gaps:=net_work_gaps inj
  have nz : q/(1-q)≠0:=gaps.2.2.1
  have c : 1-q=(d 0-d 1)/(d 0-d 2):=gaps.2.2.2.1
  have k : q/(1-q)=(d 1-d 2)/(d 0-d 1):=gaps.2.2.2.2
  have h01:=dirs 0 1 2 (by decide) (by decide) (by decide)
  change A 2 0 1=u 2 1*u 0 2 ∧ A 0 0 1=netWorkFactor d 0 1 2*u 2 0*u 2 1 ∧
    A 1 0 1= -A 0 0 1-A 2 0 1 at h01
  have f01 : netWorkFactor d 0 1 2 = q/(1-q) := by
    unfold netWorkFactor
    exact k.symm
  rw [f01] at h01
  have h02:=dirs 0 2 1 (by decide) (by decide) (by decide)
  change A 1 0 2=u 1 2*u 0 1 ∧ A 0 0 2=netWorkFactor d 0 2 1*u 1 0*u 1 2 ∧
    A 2 0 2= -A 0 0 2-A 1 0 2 at h02
  have f02 : netWorkFactor d 0 2 1 = -q := by
    unfold netWorkFactor
    dsimp [q,netWorkLambda];ring
  rw [f02] at h02
  have h10:=dirs 1 0 2 (by decide) (by decide) (by decide)
  change A 2 1 0=u 2 0*u 1 2 ∧ A 1 1 0=netWorkFactor d 1 0 2*u 2 1*u 2 0 ∧
    A 0 1 0= -A 1 1 0-A 2 1 0 at h10
  have f10 : netWorkFactor d 1 0 2 = -(1/(1-q)) := by
    unfold netWorkFactor
    rw [c];simp only [one_div,inv_div];rw [show d 1-d 0= -(d 0-d 1) by ring,div_neg]
  rw [f10] at h10
  have h12:=dirs 1 2 0 (by decide) (by decide) (by decide)
  change A 0 1 2=u 0 2*u 1 0 ∧ A 1 1 2=netWorkFactor d 1 2 0*u 0 1*u 0 2 ∧
    A 2 1 2= -A 1 1 2-A 0 1 2 at h12
  have f12 : netWorkFactor d 1 2 0 = -(1/q) := by
    unfold netWorkFactor
    dsimp [q,netWorkLambda];simp only [one_div,inv_div];ring
  rw [f12] at h12
  have h20:=dirs 2 0 1 (by decide) (by decide) (by decide)
  change A 1 2 0=u 1 0*u 2 1 ∧ A 2 2 0=netWorkFactor d 2 0 1*u 1 2*u 1 0 ∧
    A 0 2 0= -A 2 2 0-A 1 2 0 at h20
  have f20 : netWorkFactor d 2 0 1 = -(1-q) := by
    unfold netWorkFactor
    rw [c,show d 2-d 0= -(d 0-d 2) by ring,div_neg]
  rw [f20] at h20
  have h21:=dirs 2 1 0 (by decide) (by decide) (by decide)
  change A 0 2 1=u 0 1*u 2 0 ∧ A 2 2 1=netWorkFactor d 2 1 0*u 0 2*u 0 1 ∧
    A 1 2 1= -A 2 2 1-A 0 2 1 at h21
  have f21 : netWorkFactor d 2 1 0 = 1/(q/(1-q)) := by
    unfold netWorkFactor
    rw [k];simp only [one_div,inv_div];rw [show d 2-d 1= -(d 1-d 2) by ring,show d 1-d 0= -(d 0-d 1) by ring,neg_div_neg_eq]
  rw [f21] at h21
  intro b
  fin_cases b
  · change A 0 0 1 = q/(1-q)*u 2 0*u 2 1 ∧ A 1 0 1 = -u 0 2*u 2 1-q/(1-q)*u 2 0*u 2 1
    simp only [h01.2.2,h01.2.1,h01.1]
    constructor <;> ring
  · change A 0 0 2 = -q*u 1 0*u 1 2 ∧ A 1 0 2 = u 0 1*u 1 2
    simp only [h02.2.2,h02.2.1,h02.1]
    constructor <;> ring
  · change A 0 1 0 = -u 2 0*u 1 2+u 2 0*u 2 1/(1-q) ∧ A 1 1 0 = -u 2 0*u 2 1/(1-q)
    simp only [h10.2.2,h10.2.1,h10.1]
    constructor <;> ring
  · change A 0 1 2 = u 0 2*u 1 0 ∧ A 1 1 2 = -u 0 1*u 0 2/q
    simp only [h12.2.2,h12.2.1,h12.1]
    constructor <;> ring
  · change A 0 2 0 = (1-q)*u 1 0*u 1 2-u 1 0*u 2 1 ∧ A 1 2 0 = u 1 0*u 2 1
    simp only [h20.2.2,h20.2.1,h20.1]
    constructor <;> ring
  · change A 0 2 1 = u 0 1*u 2 0 ∧ A 1 2 1 = -u 0 1*(u 0 2+(q/(1-q))*u 2 0)/(q/(1-q))
    simp only [h21.2.2,h21.2.1,h21.1]
    constructor
    · ring
    · have quotient (K a b e : ℝ) (hn : K≠0) : -(1/K*b*a)-a*e= -a*(b+K*e)/K := by
        field_simp; ring
      exact quotient _ _ _ _ nz
end
end Ericksen.OneTwist
