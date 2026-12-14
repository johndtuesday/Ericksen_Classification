import AppendixJ.FlashFlow

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-! Evaluate the coefficient checks with constructor recursors. The
lemmas in this file permit using the same correctness theorem on large
spatial derivatives without a second interpretation of the arithmetic. -/
namespace Fast
def mass : Form → ℕ :=
  Form.rec (motive := fun _ => ℕ) id 1 1 (fun _ n => n)
    (fun _ _ x y => x+y) (fun _ _ x y => x+y) (fun _ _ x y => x*y) (fun _ n x => x^n)
def degree : Form → ℕ :=
  Form.rec (motive := fun _ => ℕ) (fun _ => 0) 1 0 (fun _ n => n)
    (fun _ _ x y => max x y) (fun _ _ x y => max x y) (fun _ _ x y => x+y) (fun _ n x => x*n)
def read : Form → ℤ :=
  Form.rec (motive := fun _ => ℤ) Int.ofNat (2^192) ((2^192)^256) (fun _ n => -n)
    (fun _ _ x y => x+y) (fun _ _ x y => x-y) (fun _ _ x y => x*y) (fun _ n x => x^n)
def test (p : Form) : Bool :=
  decide (read p = 0) && decide (mass p < 2^192) && decide (degree p < 256)
theorem test_eq (p : Form) : test p = zeroTest p := by
  have hm : mass p = p.mass := by induction p <;> simp_all [mass,Form.mass]
  have hd : degree p = p.degree := by clear hm; induction p <;> simp_all [degree,Form.degree]
  have hr : read p = p.read (2^192 : ℤ) ((2^192)^256) := by
    clear hm hd; induction p <;> simp_all only [read,Form.read]; rfl
  simp only [test,zeroTest,hr,hm,hd]
  rw [Bool.and_assoc, Bool.and_comm (decide (_ = (0:ℤ)))]

def insert (k : ℕ) (v : Ratio) : Store → Store :=
  Store.rec (motive := fun _ => Store) (.tip .nil k v .nil)
    (fun l i w r a b => if k == i then .tip l i (v.add w) r
      else if k < i then .tip a i w r else .tip l i w b)
def enter : Data → Store → Store :=
  List.rec (motive := fun _ => Store → Store) id
    (fun z _ f s => f (insert z.1 z.2 s))
def terms : Store → Data → Data :=
  Store.rec (motive := fun _ => Data → Data) id
    (fun _ k w _ a b t => if test w.num then a (b t) else (k,w)::a (b t))
def clean (p : Data) := terms (enter p .nil) []
theorem insert_eq (k : ℕ) (v : Ratio) (s : Store) : insert k v s = put k v s := by
  induction s <;> simp_all [insert,put]
theorem enter_eq (p : Data) : enter p = load p := by
  induction p with
  | nil => funext s; rfl
  | cons z p ih => rcases z with ⟨k,v⟩; funext s; simp_all [enter,load,insert_eq]
theorem terms_eq (s : Store) : terms s = returnTerms s := by
  induction s with
  | nil => funext t; rfl
  | tip l i w r hl hr => funext t; simp_all [terms,returnTerms,test_eq]
theorem clean_eq (p : Data) : clean p = collect p := by rw [clean,terms_eq,enter_eq,collect]

def byScale (c : Ratio) : Data → Data :=
  List.rec (motive := fun _ => Data) [] (fun z _ l => (z.1,c.mul z.2)::l)
def byRow (i : ℕ) (c : Ratio) : Data → Data :=
  List.rec (motive := fun _ => Data) [] (fun z _ l => (i+z.1,c.mul z.2)::l)
def byProd (q : Data) : Data → Data :=
  List.rec (motive := fun _ => Data) [] (fun z _ l => byRow z.1 z.2 q ++ l)
theorem byScale_eq (c : Ratio) (p : Data) : byScale c p = scaled c p := by
  induction p with
  | nil => rfl
  | cons z p ih => rcases z with ⟨k,v⟩; simp_all [byScale,scaled]
theorem byRow_eq (i : ℕ) (c : Ratio) (p : Data) : byRow i c p = row i c p := by
  induction p with
  | nil => rfl
  | cons z p ih => rcases z with ⟨k,v⟩; simp_all [byRow,row]
theorem byProd_eq (p q : Data) : byProd q p = product p q := by
  induction p <;> simp_all [byProd,product,byRow_eq]

def mix (p q : Bag) : Bag :=
  ⟨p.ok && q.ok && fits p.data && fits q.data,byProd q.data p.data⟩
def convolution (p q : Coeffs) (n : ℕ) : ℕ → Bag :=
  Nat.rec (motive := fun _ => Bag) Bag.empty (fun i c => c.add (mix (p i) (q (n-i))))
theorem convolution_eq (p q : Coeffs) (n i : ℕ) : convolution p q n i = conv p q n i := by
  induction i <;> simp_all [convolution,conv,mix,Bag.mul,byProd_eq]

def run (x : Fin 17 → Coeffs) : Expr → Coeffs :=
  Expr.rec (motive := fun _ => Coeffs) x (fun _ => Bag.empty)
    (fun _ _ p q n => (p n).add (q n))
    (fun _ _ p q n => convolution p q n (n+1))
    (fun w _ p n => ⟨(p n).ok,byScale w (p n).data⟩)
    (fun _ p n => ⟨(p n).ok,clean (p n).data⟩)

theorem run_eq (x : Fin 17 → Coeffs) (e : Expr) : run x e = extract x e := by
  induction e <;> funext n <;>
    simp_all [run,extract,byScale_eq,Bag.scale,clean_eq,Bag.trim,convolution_eq]
end Fast

end
end Ericksen.AppendixJ.Collision
