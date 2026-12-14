import Ericksen.TiltFrame
import Mathlib.Topology.Separation.Connected

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Local Compatibility

/-- Values and ordinary derivatives of the one-variable profiles at one tilt level.
The two force components are f*a+u and g*a+v. -/
structure CurlJet where
  τ : ℝ
  P : ℝ
  l : ℝ
  m : ℝ
  dl : ℝ
  dm : ℝ
  f : ℝ
  g : ℝ
  u : ℝ
  v : ℝ
  df : ℝ
  dg : ℝ
  du : ℝ
  dv : ℝ

namespace CurlJet

def transverse (j : CurlJet) (a : ℝ) := j.l*a+j.m
def offset (j : CurlJet) (a : ℝ) := (j.dl*a+j.dm)*a+j.P*j.transverse a/j.τ
def normalRate (j : CurlJet) (a : ℝ) :=
  ((j.P^2-3*j.P*a+2*(a^2+(j.transverse a)^2))/j.τ-
    (j.dl*a+j.dm)*j.transverse a-j.l*j.offset a)/(1+j.l^2)
def tangentRate (j : CurlJet) (a : ℝ) := j.l*j.normalRate a+j.offset a

/-- The unexpanded closed-force expression with both pressure slopes retained. -/
def curl (j : CurlJet) (a : ℝ) :=
  (j.dg*a+j.dv)*a+j.g*j.normalRate a-(j.df*a+j.du)*j.transverse a-j.f*j.tangentRate a+
    (j.transverse a*(j.f*a+j.u)+(j.P-a)*(j.g*a+j.v))/j.τ

def leading (j : CurlJet) :=
  j.dg-j.dl*j.f-j.l*j.df+(1/j.τ-2*j.l*j.dl/(1+j.l^2))*(j.g-j.l*j.f)

theorem solves_rates (j : CurlJet) (a b na ta nb tb : ℝ)
    (hb : b=j.transverse a) (hn : nb=(j.dl*a+j.dm)*a+j.l*na)
    (ht : tb=(j.dl*a+j.dm)*b+j.l*ta)
    (comm : nb-ta= -j.P*b/j.τ)
    (flat : na+tb=(j.P^2-3*j.P*a+2*(a^2+b^2))/j.τ) :
    na=j.normalRate a ∧ ta=j.tangentRate a := by
  subst b
  have t : ta=j.l*na+j.offset a := by unfold offset; linear_combination hn-comm
  have q : na=j.normalRate a := by
    unfold normalRate
    apply (eq_div_iff (show 1+j.l^2≠0 by positivity)).2
    rw [ht,t] at flat; linear_combination flat
  exact ⟨q,by rw [t,q]; rfl⟩

/-- The coefficient is computed for arbitrary offsets and slopes. -/
theorem curl_quadratic (j : CurlJet) (h : j.τ≠0) (a : ℝ) :
    j.curl a = j.leading*a^2 + ((j.curl 1-j.curl (-1))/2)*a+j.curl 0 := by
  let d := 1+j.l^2
  have leadingRate : (2*(1+j.l^2)/j.τ-2*j.l*j.dl)/(1+j.l^2)=
      2/j.τ-2*j.l*j.dl/(1+j.l^2) := by field_simp [h,show 1+j.l^2≠0 by positivity]
  let A := (2*(1+j.l^2)/j.τ-2*j.l*j.dl)/(1+j.l^2)
  let B := ((-3*j.P+4*j.l*j.m-j.l^2*j.P)/j.τ-j.dl*j.m-2*j.dm*j.l)/d
  let C := ((j.P^2+2*j.m^2-j.l*j.P*j.m)/j.τ-j.dm*j.m)/d
  have expand (x : ℝ) : j.normalRate x=A*x^2+B*x+C := by
    unfold normalRate offset transverse A B C d; ring
  have lead : j.leading=j.dg-j.l*j.df-j.f*j.dl+(j.l*j.f-j.g)/j.τ+(j.g-j.f*j.l)*A := by
    dsimp only [A]; rw [leadingRate]; unfold leading; ring
  simp only [curl,tangentRate,expand,offset,transverse,lead]; ring

theorem derivative_leading (j : CurlJet) (h : j.τ≠0) (l f g : ℝ → ℝ)
    (lv : l j.τ=j.l) (fv : f j.τ=j.f) (gv : g j.τ=j.g)
    (ld : HasDerivAt l j.dl j.τ) (fd : HasDerivAt f j.df j.τ) (gd : HasDerivAt g j.dg j.τ) :
    j.leading = (1+j.l^2)/j.τ * deriv (fun z => z*(g z-l z*f z)/(1+l z^2)) j.τ := by
  have nd : 1+l j.τ^2≠0 := by positivity
  have der := ((hasDerivAt_id j.τ).mul (gd.sub (ld.mul fd))).div
    ((hasDerivAt_const j.τ (1:ℝ)).add (ld.pow 2)) nd
  rw [show deriv (fun z => z*(g z-l z*f z)/(1+l z^2)) j.τ=_ from der.deriv]
  simp only [id_eq,lv,fv,gv,one_mul,zero_add,pow_one,leading]
  field_simp [h,show 1+j.l^2≠0 by positivity]; ring

end CurlJet

/-- A nonzero quadratic leading coefficient gives at most two values at the given level. -/
theorem quadratic_fibre {A B C x₀ : ℝ} (nz : A≠0) (root : A*x₀^2+B*x₀+C=0) :
    {x : ℝ | A*x^2+B*x+C=0} ⊆ {x₀,-B/A-x₀} := by
  intro x hx
  change A*x^2+B*x+C=0 at hx
  have e : (x-x₀)*(A*(x+x₀)+B)=0 := by linear_combination hx-root
  rcases mul_eq_zero.mp e with a | b
  · exact Or.inl (sub_eq_zero.mp a)
  · right; change x= -B/A-x₀
    apply (eq_sub_iff_add_eq).2; apply (eq_div_iff nz).2; linarith [mul_comm A (x+x₀)]

theorem constant_on_level {E : Type*} [TopologicalSpace E] {S : Set E}
    (connected : IsPreconnected S) (a : E → ℝ) (ct : ContinuousOn a S)
    {A B C : ℝ} (nz : A≠0) (eq : ∀ x∈S,A*(a x)^2+B*a x+C=0) :
    ∀ x∈S,∀ y∈S,a x=a y := by
  intro x hx y hy
  have sub := quadratic_fibre nz (eq x hx)
  have fin : (a '' S).Finite := (Set.toFinite ({a x,-B/A-a x} : Set ℝ)).subset
    (by rintro _ ⟨z,hz,rfl⟩; exact sub (eq z hz))
  by_contra ne
  exact (connected.image a ct).infinite_of_nontrivial ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ne⟩ fin

end
end Ericksen.Tilt
