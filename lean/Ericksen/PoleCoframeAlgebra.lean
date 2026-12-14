import Ericksen.ProperPoleGaussComparison
namespace Ericksen.OneTwist
open Matrix Filter Topology Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Oriented determinant of two spatial covectors, in radius-height order. -/
def poleWedge (a b : Fin 2 → ℝ) := a 0*b 1-a 1*b 0

/-- Signed Cartesian pairing of two spatial covectors. -/
def poleDot (e f : ℝ) (a b : Fin 2 → ℝ) := e*a 0*b 0+f*a 1*b 1

/-- Every row has a unique pair of coframe readings when the oriented
area is nonzero. This existence formula needs no positive definiteness. -/
theorem pole_row_expansion {a b : Fin 2 → ℝ} (nonzero : poleWedge a b≠0) (v : Fin 2 → ℝ) :
    ∃ x y : ℝ,∀ k,v k=x*a k+y*b k := by
  refine ⟨poleWedge v b/poleWedge a b,poleWedge a v/poleWedge a b,?_⟩
  intro k
  field_simp [nonzero]
  fin_cases k <;> dsimp [poleWedge] <;> ring

/-- The derivative of a coframe with constant signed Gram matrix is
determined by one scalar in each differentiation direction. -/
theorem pole_orthogonal_row_derivative {a b da db : Fin 2 → ℝ} {e f s t : ℝ}
    (basis : poleWedge a b≠0) (ns : s≠0) (nt : t≠0)
    (aa : poleDot e f a a=s) (bb : poleDot e f b b=t) (ab : poleDot e f a b=0)
    (d₁ : poleDot e f da a=0) (d₂ : poleDot e f db b=0)
    (d₃ : poleDot e f da b+poleDot e f db a=0) :
    ∃ w : ℝ, (∀ k,da k=w*b k) ∧ ∀ k,db k= -(t/s)*w*a k := by
  obtain ⟨x,w,hx⟩:=pole_row_expansion basis da
  obtain ⟨y,v,hy⟩:=pole_row_expansion basis db
  have expand (r c : Fin 2 → ℝ) (α β : ℝ) (eq : ∀ k,r k=α*a k+β*b k) :
      poleDot e f r c=α*poleDot e f a c+β*poleDot e f b c := by
    unfold poleDot;rw [eq,eq];ring
  have ba : poleDot e f b a=0 := by convert ab using 1;unfold poleDot;ring
  rw [expand da a x w hx,aa,ba,mul_zero,add_zero] at d₁
  rw [expand db b y v hy,ab,bb,mul_zero,zero_add] at d₂
  have x0:=(mul_eq_zero.mp d₁).resolve_right ns
  have v0:=(mul_eq_zero.mp d₂).resolve_right nt
  rw [expand da b x w hx,expand db a y v hy,ab,bb,aa,ba] at d₃
  simp only [mul_zero,zero_add,add_zero] at d₃
  have val : y= -(t/s)*w := by field_simp [ns];linear_combination d₃
  exact ⟨w,fun k=>by simpa only [x0,zero_mul,zero_add] using hx k,
    fun k=>by simpa only [v0,val,zero_mul,add_zero] using hy k⟩

/-- With coframe structure equations da = -A a∧b and db = B a∧b,
the curl of a column of a constant diagonal tensor has this explicit
coframe expression. The two constants are its covariant coefficients. -/
theorem pole_dyad_curl_algebra {a b : Fin 2 → ℝ} {da db : Fin 2 → Fin 2 → ℝ}
    {q r A B D u v : ℝ} {w : Fin 2 → ℝ} (scale : q*r= -1)
    (turna : ∀ k m,da k m=w k*b m) (turnb : ∀ k m,db k m=q*w k*a m)
    (ca : da 0 1-da 1 0= -A*D) (cb : db 0 1-db 1 0=B*D) (k : Fin 2) :
    let dm (j m : Fin 2):=u*(da j m*a k+a m*da j k)+v*(db j m*b k+b m*db j k)
    dm 0 1-dm 1 0= -(u+q*v)*D*(A*a k+r*B*b k) := by
  intro dm
  simp_rw [turna] at ca
  simp_rw [turnb] at cb
  have rev : w 0*a 1-w 1*a 0= -r*B*D := by
    linear_combination -r*cb+(w 0*a 1-w 1*a 0)*scale
  dsimp only [dm]
  simp_rw [turna,turnb]
  linear_combination (u+q*v)*(a k*ca+b k*rev)
end
end Ericksen.OneTwist
