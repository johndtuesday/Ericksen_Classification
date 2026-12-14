import Ericksen.VolterraPaths
import Ericksen.CartesianRulers

namespace Ericksen.Frame
noncomputable section
open Set Local Compatibility
namespace AnalyticArcLift
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def linear (L : E →L[ℝ] F) : AnalyticArcLift L :=
  ⟨L.compLeftContinuousCompact UnitTime,fun _ _ => (L.compLeftContinuousCompact UnitTime).analyticAt _,fun _ _ => rfl⟩

def const (c : F) : AnalyticArcLift (fun _ : E => c) :=
  ⟨fun _ => constantArc c,fun _ _ => analyticAt_const,fun _ _ => rfl⟩

def comp {f : E → F} {g : F → G} (b : AnalyticArcLift g) (a : AnalyticArcLift f) :
    AnalyticArcLift (fun x => g (f x)) :=
  ⟨b.act ∘ a.act,fun p _ => (b.analytic _ trivial).comp (a.analytic p trivial),
    fun p t => (b.eval (a.act p) t).trans (congrArg g (a.eval p t))⟩

def add {f g : E → F} (a : AnalyticArcLift f) (b : AnalyticArcLift g) :
    AnalyticArcLift (fun x => f x+g x) :=
  ⟨fun p => a.act p + b.act p,fun p _ => (a.analytic p trivial).add (b.analytic p trivial),
    fun p t => congrArg₂ (·+·) (a.eval p t) (b.eval p t)⟩

def neg {f : E → F} (a : AnalyticArcLift f) : AnalyticArcLift (fun x => -f x) :=
  ⟨fun p => -a.act p,fun p _ => (a.analytic p trivial).neg,
    fun p t => congrArg Neg.neg (a.eval p t)⟩

def sub {f g : E → F} (a : AnalyticArcLift f) (b : AnalyticArcLift g) :
    AnalyticArcLift (fun x => f x-g x) := by simpa only [sub_eq_add_neg] using a.add b.neg

def mul {f g : E → ℝ} (a : AnalyticArcLift f) (b : AnalyticArcLift g) :
    AnalyticArcLift (fun x => f x*g x) :=
  ⟨fun p => a.act p*b.act p,fun p _ => (a.analytic p trivial).mul (b.analytic p trivial),
    fun p t => congrArg₂ (·*·) (a.eval p t) (b.eval p t)⟩

def sum {n} {f : Fin n → E → ℝ} (a : ∀ i, AnalyticArcLift (f i)) :
    AnalyticArcLift (fun x => ∑ i, f i x) :=
  ⟨fun p => ∑ i,(a i).act p,fun p _ => Finset.univ.analyticAt_sum fun i _ => (a i).analytic p trivial,
    fun p t => by simp [ContinuousMap.sum_apply,fun i => (a i).eval p t]⟩

private def pairL : Arc F × Arc G →L[ℝ] Arc (F × G) :=
  LinearMap.mkContinuous {
    toFun := fun p => p.1.prodMk p.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } 1 (fun p => by
      rw [one_mul]; apply (ContinuousMap.norm_le _ (norm_nonneg p)).2; intro t
      exact max_le (le_trans (p.1.norm_coe_le_norm t) (le_max_left _ _))
        (le_trans (p.2.norm_coe_le_norm t) (le_max_right _ _)))

def pair {f : E → F} {g : E → G} (a : AnalyticArcLift f) (b : AnalyticArcLift g) :
    AnalyticArcLift (fun x => (f x,g x)) :=
  ⟨fun p => pairL (a.act p,b.act p),fun p _ => ((pairL (F := F) (G := G)).analyticAt _).comp
      ((a.analytic p trivial).prod (b.analytic p trivial)),
    fun p t => Prod.ext (a.eval p t) (b.eval p t)⟩

private def piL {n : ℕ} : (Fin n → Arc F) →L[ℝ] Arc (Fin n → F) :=
  LinearMap.mkContinuous {
    toFun := ContinuousMap.pi
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } 1 (fun p => by
      rw [one_mul]; apply (ContinuousMap.norm_le _ (norm_nonneg p)).2; intro t
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun i =>
        ((p i).norm_coe_le_norm t).trans (norm_le_pi_norm _ i))

def pi {n} {f : Fin n → E → F} (a : ∀ i, AnalyticArcLift (f i)) :
    AnalyticArcLift (fun x i => f i x) :=
  ⟨fun p => piL (fun i => (a i).act p),fun p _ => ((piL (F := F) (n := n)).analyticAt _).comp (AnalyticAt.pi fun i => (a i).analytic p trivial),
    fun p t => funext fun i => (a i).eval p t⟩
end AnalyticArcLift

private def slot (i : Fin 17) : RulerData →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
private def spatialColumn (i j : Fin 3) : RulerData →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
private def materialColumn (i j : Fin 3) : RulerData →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).comp ((ContinuousLinearMap.proj i : RulerColumns →L[ℝ] V).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private theorem poly_lift (P : Poly 17) :
    Nonempty (AnalyticArcLift (fun z : RulerData => MvPolynomial.eval z.1 P)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show Nonempty (AnalyticArcLift (fun _ : RulerData => r)) from ⟨.const r⟩)
  | add p q ih jh => simpa using (show Nonempty _ from ⟨ih.some.add jh.some⟩)
  | mul_X p i ih => simpa [slot] using (show Nonempty _ from ⟨ih.some.mul (.linear (slot i))⟩)

private def coeffLift (i j k : Fin 3) : AnalyticArcLift (fun X : RulerData => coeff (brackets X.1) i j k) := by
  have val (s) : AnalyticArcLift (fun X : RulerData => brackets X.1 s) := .linear (slot (into17 (into15 s)))
  apply Classical.choice
  fin_cases i <;> fin_cases j <;> simp only [coeff,Fin.isValue,Fin.val_zero,Fin.val_one,Fin.reduceFinMk] <;>
    first | exact ⟨val _⟩ | exact ⟨(val _).neg⟩ | exact ⟨.const (0 : ℝ)⟩

private def gammaLift (w : Vec 3) (i j k : Fin 3) :
    AnalyticArcLift (fun X : RulerData => gamma w (brackets X.1) i j k) :=
  (.const (2*w k)⁻¹ : AnalyticArcLift (fun _ : RulerData => (2*w k)⁻¹)).mul
    ((((AnalyticArcLift.const (w k)).mul (coeffLift i j k)).sub
      ((AnalyticArcLift.const (w i)).mul (coeffLift j k i))).add
      ((AnalyticArcLift.const (w j)).mul (coeffLift k i j)))

def cartesianArcLift (d : Vec 3) (α : Fin 3) : AnalyticArcLift (cartesianRate d α) := by
  let scalar (i) := (AnalyticArcLift.linear (spatialColumn i α)).mul (AnalyticArcLift.const (d i)⁻¹)
  let frame (w : Vec 3) (A : Fin 3 → Fin 3 → RulerData →L[ℝ] ℝ) (i j b : Fin 3) :=
    AnalyticArcLift.sum fun k => (gammaLift w i j k).mul (.linear (A k b))
  let v := AnalyticArcLift.pi fun j : Fin 17 => AnalyticArcLift.sum fun i =>
    (scalar i).mul (poly_lift (circuit d (geometricRhs d) i j)).some
  let cols (w : Vec 3) (A : Fin 3 → Fin 3 → RulerData →L[ℝ] ℝ) :=
    AnalyticArcLift.pi fun j => AnalyticArcLift.pi fun b => AnalyticArcLift.sum fun i =>
      (scalar i).mul (frame w A i j b)
  let last := AnalyticArcLift.pi fun b => AnalyticArcLift.sum fun i =>
    (scalar i).mul (.linear (materialColumn i b))
  convert v.pair ((cols d spatialColumn).pair ((cols (fun _ => 1) materialColumn).pair last)) using 1

theorem cartesian_arc_rate_analytic (d : Vec 3) (i : Fin 3) :
    AnalyticOnNhd ℝ (cartesianArcLift d i).act univ := (cartesianArcLift d i).analytic

theorem cartesian_arc_rate_apply (d : Vec 3) (i : Fin 3) (p : Arc RulerData) (t : UnitTime) :
    (cartesianArcLift d i).act p t = cartesianRate d i (p t) := (cartesianArcLift d i).eval p t
end
end Ericksen.Frame
