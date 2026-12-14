import Ericksen.RankOnePrincipalFrame
import Ericksen.PhysicalClockSpacing
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A director-independent rank-one-locus test: some entry of the simple-line
projector varies in a repeated eigendirection at the physical mark. -/
def nonplanarProjector (A : V→Mat) (m s : ℝ) (x : V) : Prop :=
  ∃ w : V,(A x).mulVec w=m • w ∧ ∃ i j : Fin 3,fderiv ℝ (fun y=>simpleLineProjector m s (A y) i j) x w≠0

/-- Differentiating the measured unit dyad recovers the normal's rate by
applying the resulting matrix to the normal. This gives a sign-independent
test for the vanishing of the directional shape measurement. -/
theorem ruling_projector_rate {n : V→V} {P : V→Mat} {x : V} (dn : DifferentiableAt ℝ n x)
    (unit : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1) (germ : ∀ᶠ y in 𝓝 x,P y=vecMulVec (n y) (n y)) (w : V) :
    (∀ i j : Fin 3,fderiv ℝ (fun y=>P y i j) x w=0) ↔ fderiv ℝ n x w=0 := by
  let a:=fderiv ℝ n x w
  have d (i j : Fin 3) : fderiv ℝ (fun y=>P y i j) x w=a i*n x j+n x i*a j := by
    have eq : (fun y=>P y i j) =ᶠ[𝓝 x] fun y=>n y i*n y j := germ.mono fun _ h=>congrFun (congrFun h i) j
    have di (i : Fin 3):=hasFDerivAt_pi'.mp dn.hasFDerivAt i
    rw [eq.fderiv_eq,((di i).mul (di j)).fderiv];simp [a];ring
  constructor
  · intro h
    have hz (i : Fin 3) : a i*dot (n x) (n x)+n x i*dot a (n x)=0 := by
      calc
        _=∑ j,(a i*n x j+n x i*a j)*n x j := by simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _;ring
        _=0 := by simp only [←d,h,zero_mul,Finset.sum_const_zero]
    funext i
    simpa only [unit.self_of_nhds,show dot a (n x)=0 from ruling_normal_tangent dn unit w,mul_one,mul_zero,add_zero] using hz i
  · intro h i j;rw [d,show a=0 from h];simp

/-- The physical projector test is equivalent to nonzero director shape
in some tangent direction, for either sign of any local unit lift. -/
theorem nonplanar_projector_iff {A : V→Mat} {m s : ℝ} {x : V} {n : V→V}
    (ds : m≠s) (dn : DifferentiableAt ℝ n x)
    (g : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1 ∧ simpleLineProjector m s (A y)=vecMulVec (n y) (n y)) :
    nonplanarProjector A m s x ↔ ∃ w : V,dot w (n x)=0 ∧ fderiv ℝ n x w≠0 := by
  have nn : n x≠0 := by intro e;have h:=g.self_of_nhds.1;simp [e,dot] at h
  have per (v : V) : (A x).mulVec v=m • v ↔ dot v (n x)=0 := by
    rw [←projector_kernel_iff m s ds,g.self_of_nhds.2,line_dyad_action,smul_eq_zero]
    simp [nn,show dot (n x) v=dot v (n x) from dotProduct_comm ..]
  have rate (v : V):=ruling_projector_rate dn (g.mono fun _ a=>a.1) (g.mono fun _ a=>a.2) v
  constructor
  · rintro ⟨v,h,i,j,ne⟩
    exact ⟨v,(per v).mp h,fun hv=>ne ((rate v).mpr hv i j)⟩
  · rintro ⟨v,h,ne⟩
    refine ⟨v,(per v).mpr h,?_⟩
    by_contra! z;exact ne ((rate v).mp z)

end
end Ericksen.Repeated
