import AppendixJ.ScaleFiberPivot

set_option maxHeartbeats 1200000
namespace Ericksen.AppendixJ
variable {K A : Type*} [Field K] [CommRing A] (g : A →+* K) (e : A →+* ℂ)

/-- Common fraction presentations of a rational function and its value
at a closed point. The denominator must survive at that point. -/
def FractionValue (a : K) (b : ℂ) : Prop :=
  ∃ n d : A, e d ≠ 0 ∧ a * g d = g n ∧ b * e d = e n

theorem fraction_polynomial (n : A) : FractionValue g e (g n) (e n) :=
  ⟨n,1,by simp,by simp,by simp⟩

variable {g e} {a c : K} {b d : ℂ}

theorem FractionValue.add (h : FractionValue g e a b) (k : FractionValue g e c d) :
    FractionValue g e (a+c) (b+d) := by
  obtain ⟨m,s,ms,hg,he⟩ := h
  obtain ⟨n,t,nt,kg,ke⟩ := k
  refine ⟨m*t+n*s,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← hg,← kg]; ring
  · rw [map_add,map_mul,map_mul,map_mul,← he,← ke]; ring

theorem FractionValue.mul (h : FractionValue g e a b) (k : FractionValue g e c d) :
    FractionValue g e (a*c) (b*d) := by
  obtain ⟨m,s,ms,hg,he⟩ := h
  obtain ⟨n,t,nt,kg,ke⟩ := k
  refine ⟨m*n,s*t,by rw [map_mul]; exact mul_ne_zero ms nt,?_,?_⟩
  · rw [map_mul,map_mul,← hg,← kg]; ring
  · rw [map_mul,map_mul,← he,← ke]; ring

theorem FractionValue.neg (h : FractionValue g e a b) : FractionValue g e (-a) (-b) := by
  obtain ⟨n,t,nt,hg,he⟩ := h
  exact ⟨-n,t,nt,by rw [neg_mul,hg,map_neg],by rw [neg_mul,he,map_neg]⟩

theorem FractionValue.unique (sp : RingHom.ker g ≤ RingHom.ker e)
    (h : FractionValue g e a b) (k : FractionValue g e a d) : b = d := by
  obtain ⟨m,s,ms,hg,he⟩ := h
  obtain ⟨n,t,nt,kg,ke⟩ := k
  have z : g (m*t-n*s) = 0 := by rw [map_sub,map_mul,map_mul,← hg,← kg]; ring
  have eq := RingHom.mem_ker.mp (sp (RingHom.mem_ker.mpr z))
  rw [map_sub,map_mul,map_mul,← he,← ke,sub_eq_zero] at eq
  apply mul_right_cancel₀ (mul_ne_zero ms nt)
  calc
    _ = b * e s * e t := by ring
    _ = _ := eq
    _ = _ := by ring

theorem FractionValue.inverse (sp : RingHom.ker g ≤ RingHom.ker e)
    (h : FractionValue g e a b) (nz : b ≠ 0) :
    a ≠ 0 ∧ FractionValue g e a⁻¹ b⁻¹ := by
  have na : a ≠ 0 := by
    intro z
    subst a
    exact nz (h.unique sp (by simpa using fraction_polynomial g e 0))
  obtain ⟨n,t,nt,hg,he⟩ := h
  exact ⟨na,t,n,he ▸ mul_ne_zero nz nt,by rw [← hg,inv_mul_cancel_left₀ na],
    by rw [← he,inv_mul_cancel_left₀ nz]⟩

/-- Local ring inside the chosen field. -/
def fractionRingAt (g : A →+* K) (e : A →+* ℂ) : Subring K where
  carrier := {a | ∃ b, FractionValue g e a b}
  zero_mem' := ⟨0,by simpa using fraction_polynomial g e 0⟩
  one_mem' := ⟨1,by simpa using fraction_polynomial g e 1⟩
  add_mem' := by rintro _ _ ⟨b,h⟩ ⟨d,k⟩; exact ⟨b+d,h.add k⟩
  mul_mem' := by rintro _ _ ⟨b,h⟩ ⟨d,k⟩; exact ⟨b*d,h.mul k⟩
  neg_mem' := by rintro _ ⟨b,h⟩; exact ⟨-b,h.neg⟩

def localPolynomial (g : A →+* K) (e : A →+* ℂ) : A →+* fractionRingAt g e :=
  g.codRestrict _ (fun n => ⟨e n,fraction_polynomial g e n⟩)

variable (sp : RingHom.ker g ≤ RingHom.ker e)
noncomputable def fractionResidue : fractionRingAt g e →+* ℂ where
  toFun a := Classical.choose a.property
  map_one' := (Classical.choose_spec (1 : fractionRingAt g e).property).unique sp
    (by simpa using fraction_polynomial g e 1)
  map_zero' := (Classical.choose_spec (0 : fractionRingAt g e).property).unique sp
    (by simpa using fraction_polynomial g e 0)
  map_add' a c := (Classical.choose_spec (a+c).property).unique sp
    ((Classical.choose_spec a.property).add (Classical.choose_spec c.property))
  map_mul' a c := (Classical.choose_spec (a*c).property).unique sp
    ((Classical.choose_spec a.property).mul (Classical.choose_spec c.property))

theorem residue_polynomial : (fractionResidue sp).comp (localPolynomial g e) = e := by
  ext p
  exact FractionValue.unique sp (Classical.choose_spec (localPolynomial g e p).property)
    (fraction_polynomial g e p)

theorem residue_units : DetectsUnits (fractionResidue sp) := by
  intro a nz
  have h : FractionValue g e (a : K) (fractionResidue sp a) := Classical.choose_spec a.property
  obtain ⟨na,inv⟩ := h.inverse sp nz
  exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹,_,inv⟩,Subtype.ext (mul_inv_cancel₀ na)⟩

end Ericksen.AppendixJ
