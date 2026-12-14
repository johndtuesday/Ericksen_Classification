import Ericksen.ComplexRotationPrelevel
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.CrossProduct

namespace Ericksen.Plane
noncomputable section
open Set Matrix MvPolynomial Local Frame Cartesian Compatibility

/-- Complex polynomials giving the three entries of a determining row. -/
def determiningRow (d : V) (a : Fin 17) (i : Fin 3) : MvPolynomial (Fin 17) ℂ :=
  MvPolynomial.map Complex.ofRealHom (circuit d (geometricRhs d) i a)

/-- A polynomial normal to an ordered pair of determining rows. -/
def rowNormal (d : V) (p : Fin 17 × Fin 17) :=
  crossProduct (determiningRow d p.1) (determiningRow d p.2)

def normalSquare (d : V) (p : Fin 17 × Fin 17) := ∑ i,(rowNormal d p i)^2

/-- The open chart on which the squared bilinear length of the row normal
is nonzero. This tests more than independence over the complex numbers. -/
def projectionChart (d : V) (G : ℂ) (p : Fin 17 × Fin 17) : Set (AugmentedIndex → ℂ) :=
  {x | x∈rankTwoPrelevel d G ∧ eval (x ∘ Sum.inl) (normalSquare d p)≠0}

theorem row_normal_eval (d : V) (p : Fin 17 × Fin 17) (S : Fin 17 → ℂ) :
    (fun i=>eval S (rowNormal d p i))=
      crossProduct (fun i=>eval S (determiningRow d p.1 i)) (fun i=>eval S (determiningRow d p.2 i)) := by
  funext i; fin_cases i <;> simp [rowNormal,cross_apply]

theorem determining_row_map (d : V) (S : Fin 17 → ℂ) :
    (of (fun a i=>eval S (determiningRow d a i))).mulVecLin=complexKillingColumns d S := by
  ext v a
  simp [mulVecLin,mulVec,dotProduct,complexKillingColumns,determiningRow,eval_map,mul_comm]

/-- Rank two supplies two independent rows. -/
theorem rank_two_row_pair (A : Matrix (Fin 17) (Fin 3) ℂ) (rank : A.rank=2) :
    ∃ p : Fin 17 × Fin 17,crossProduct (A p.1) (A p.2)≠0 := by
  have dim : Module.finrank ℂ (Submodule.span ℂ (Set.range A))=2 :=
    A.rank_eq_finrank_span_row.symm.trans rank
  obtain ⟨a,ha⟩ : ∃ a,A a≠0 := by
    by_contra! h
    have le : Submodule.span ℂ (Set.range A)≤⊥ := by
      apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact h i
    rw [le_bot_iff.mp le] at dim; simp at dim
  by_contra! h
  have le : Submodule.span ℂ (Set.range A)≤Submodule.span ℂ {A a} := by
    apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    by_contra! neg
    exact ((crossProduct_ne_zero_iff_linearIndependent.mpr
      (LinearIndependent.pair_iff' ha |>.mpr neg))) (h (a,b))
  have cmp:=Submodule.finrank_mono le
  rw [dim,finrank_span_singleton ha] at cmp; omega

/-- A velocity perpendicular to two independent rows is proportional to their
cross product, using bilinear dot products over the complex field. -/
theorem velocity_normal_multiple (a b u : Fin 3 → ℂ) (nonzero : crossProduct a b≠0)
    (ha : dotProduct a u=0) (hb : dotProduct b u=0) :
    ∃ t : ℂ,t • crossProduct a b=u := by
  by_contra! no
  have ne:=crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' nonzero).mpr no)
  apply ne
  have triple : crossProduct (crossProduct a b) u = (dotProduct a u) • b - (dotProduct b u) • a := by
    funext i; fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring
  simp [triple,ha,hb]

/-- In each independent-row chart, the normalized velocity is a scalar
multiple of the evaluated polynomial normal. -/
theorem prelevel_normal_multiple (d : V) (G : ℂ) (x : AugmentedIndex → ℂ)
    (hx : x∈rankTwoPrelevel d G) (p : Fin 17 × Fin 17)
    (nonzero : (fun i=>eval (x ∘ Sum.inl) (rowNormal d p i))≠0) :
    ∃ t : ℂ,t • (fun i=>eval (x ∘ Sum.inl) (rowNormal d p i))=x ∘ Sum.inr := by
  rw [row_normal_eval] at nonzero ⊢
  have h:=hx.2.2.1
  rw [←determining_row_map] at h
  exact velocity_normal_multiple _ _ _ nonzero (congrFun h p.1) (congrFun h p.2)

/-- Every rank-two pair of prescribed nonzero squared length belongs to
one of the finitely many nonisotropic row charts. -/
theorem prelevel_chart_cover (d : V) (G : ℂ) (nz : G≠0) :
    rankTwoPrelevel d G=⋃ p,projectionChart d G p := by
  ext x; simp only [mem_iUnion]; constructor
  · intro hx
    let S:=x ∘ Sum.inl
    let A:=of (fun a i=>eval S (determiningRow d a i))
    have rank : A.rank=2 := by rw [Matrix.rank,show A.mulVecLin=complexKillingColumns d S from determining_row_map d S]; exact hx.2.1
    obtain ⟨p,hp⟩:=rank_two_row_pair A rank
    have n : (fun i=>eval S (rowNormal d p i))≠0 := by rw [row_normal_eval]; exact hp
    obtain ⟨t,ht⟩:=prelevel_normal_multiple d G x hx p n
    refine ⟨p,hx,?_⟩
    intro zero
    change eval S (normalSquare d p)=0 at zero
    simp only [normalSquare,map_sum,map_pow] at zero
    have total:=hx.2.2.2
    change (∑ i,((x ∘ Sum.inr) i)^2)=G at total
    rw [←ht] at total
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum] at total
    exact nz (by simpa [S,zero] using total.symm)
  · rintro ⟨p,hp⟩; exact hp.1

/-- The row chart satisfies a quadratic polynomial relation for every
velocity coordinate, with its nonvanishing leading coefficient in the state ring. -/
theorem chart_velocity_square (d : V) (G : ℂ) (p : Fin 17 × Fin 17)
    (x : AugmentedIndex → ℂ) (hx : x∈projectionChart d G p) (i : Fin 3) :
    eval (x ∘ Sum.inl) (normalSquare d p)*(x (.inr i))^2=
      G*(eval (x ∘ Sum.inl) (rowNormal d p i))^2 := by
  let S:=x ∘ Sum.inl
  let N:=fun j=>eval S (rowNormal d p j)
  have den : eval S (normalSquare d p)=∑ j,(N j)^2 := by simp [normalSquare,N]
  have nn : N≠0 := by intro eq; apply hx.2; rw [den,eq]; simp
  obtain ⟨t,ht⟩:=prelevel_normal_multiple d G x hx.1 p nn
  have each (j : Fin 3) : x (.inr j)=t*N j := (congrFun ht j).symm
  have total:=hx.1.2.2.2
  change (∑ j,(x (.inr j))^2)=G at total
  simp only [each,mul_pow,←Finset.mul_sum] at total
  change eval S (normalSquare d p)*(x (.inr i))^2=G*(N i)^2
  rw [each,den,←total]; ring

end
end Ericksen.Plane
