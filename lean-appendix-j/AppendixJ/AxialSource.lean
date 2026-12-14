import AppendixJ.AxialOrders

/-! Read a single reduced row once, independently of how many of
its linear multiples occur. A multiplied row needs one fewer order. -/
namespace Ericksen.AppendixJ.Axial
open MvPolynomial Section Radix Minus.Sparse
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 16000

structure Source where
  index : Fin 700
  scale : Form
  direct : Bool
  quadratic : Axial.Terms
  cubic : Axial.Terms
  planeCoeff : Form
  axesValues : Axial.Terms

def key (i : Fin 7) := 64^(6-i.val)

def shift (i : Fin 7) (t : Axial.Terms) : Axial.Terms :=
  t.map fun z => (key i + z.1, z.2)

theorem key_small (i : Fin 7) : small 7 (key i) = true := by
  fin_cases i <;> decide

theorem single (y : Y) (i : Fin 7) : monomial y (key i) = y i := by
  fin_cases i <;> norm_num [monomial,mon,key,Fin.ofNat']

theorem shifted (a : ℂ) (y : Y) (i : Fin 7) {t : Axial.Terms}
    (h : (t.all fun z => small 7 z.1) = true) :
    read a (monomial y) (shift i t) = y i * read a (monomial y) t := by
  induction t with
  | nil => simp [shift,read]
  | cons z t ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rcases z with ⟨k,p⟩
    change read a (monomial y) ((key i+k,p)::shift i t) = _
    rw [read,read,ih h.2,show monomial y (key i+k) = monomial y (key i) * monomial y k
      from mon_add _ _ _ _ (key_small i) h.1,single]
    ring

def plane : Region := fun _ _ => True
def onAxes : Region := fun x t => x*t = 0

def direct (r : Source) : Column :=
  ⟨r.index,0,r.scale,r.quadratic,r.cubic,r.axesValues⟩

def multiple (r : Source) (i : Fin 7) : Column :=
  ⟨r.index,i.succ,r.scale,[],shift i r.quadratic,if i = 2 then [(2,r.planeCoeff)] else []⟩

/-- Only the coefficient of x²T on the plane is requested for a
multiplied row. The normalization absorbs the z₇ = T/(2a) factor. -/
structure RowValues (a : ℂ) (f : Q) (r : Source) : Prop where
  quadratic : ∀ y : Y, Polar.sample 2 y f = read a (monomial y) r.quadratic
  cubic : r.direct = true → ∀ y : Y, Polar.sample 3 y f = read a (monomial y) r.cubic
  restriction : ∀ x t : ℂ, Polar.sample 3 (collisionPlane a x t) f =
    2*a*r.planeCoeff.read a 0*(x^2*t)
  axes : r.direct = true → ∀ x t : ℂ, x*t = 0 →
    Polar.sample 4 (collisionPlane a x t) f = read a (binary x t) r.axesValues

def Realized (J : Ideal Q) (a : ℂ) (r : Source) :=
  ∃ f, f ∈ J ∧ f ∈ vars 7^2 ∧ RowValues a f r

variable {J : Ideal Q} {a : ℂ} {r : Source}

theorem plain (h : Realized J a r) (hd : r.direct = true) :
    Matches J a onAxes (direct r) := by
  obtain ⟨f,hf,h2,z⟩ := h
  exact ⟨f,hf,h2,z.quadratic,z.cubic hd,z.axes hd⟩

theorem restriction (ha : a ≠ 0) (c x t : ℂ) (i : Fin 7)
    (ok : x*t = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    collisionPlane a x t i * (2*a*c*(x^2*t)) =
      (if i = 2 then c * (x^2*t^2) else 0) := by
  by_cases h : i = 2
  · subst i
    simp [collisionPlane]
    field_simp
    ring
  rw [if_neg h]
  rcases ok with e|rfl|e|rfl
  · rcases mul_eq_zero.mp e with rfl|rfl <;> simp
  · simp [collisionPlane]
  · contradiction
  · simp [collisionPlane]

theorem multiplied {region : Region} (ha : a ≠ 0) (h : Realized J a r)
    (sm : (r.quadratic.all fun z => small 7 z.1) = true)
    (i : Fin 7) (ok : ∀ x t, region x t → x*t = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    Matches J a region (multiple r i) := by
  obtain ⟨f,hf,h2,z⟩ := h
  refine ⟨f*X i,J.mul_mem_right _ hf,Ideal.mul_mem_right _ _ h2,?_,?_,?_⟩
  · intro y
    rw [Polar.sample_X,Polar.invisible h2,mul_zero]
    rfl
  · intro y
    rw [Polar.sample_X,z.quadratic,← shifted a y i sm]
    rfl
  · intro x t ht
    rw [Polar.sample_X,z.restriction,restriction ha _ _ _ _ (ok x t ht)]
    by_cases h : i = 2 <;> simp [multiple,h,read,binary]

end
end Ericksen.AppendixJ.Axial
