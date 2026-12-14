import AppendixJ.JetSystem

namespace Ericksen.AppendixJ.Jet
open MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
local notation "P" => MvPolynomial (Fin 17) ℂ

theorem force_map (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) :
    L ∘ forceAt d b q = forceAt d (L ∘ b) (L ∘ q) := by
  funext i
  rw [Function.comp_apply,← eval_forcing,eval_map,map_join,eval_forcing]

theorem map_second (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A)
    (q : Fin 6 → A) (t : Fin 2 → A) :
    (fun i => L ∘ second d b q t i) = second d (L ∘ b) (L ∘ q) (L ∘ t) := by
  unfold second
  rw [← force_map]
  exact funext fun i => funext fun j => map_restore L.toLinearMap _ _ _ i j

theorem map_lower {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (L : M →ₗ[ℂ] N) (r : ℂ) (R : Fin 27 → M) (t : Fin 2 → M) :
    L ∘ lower r R t = lower r (L ∘ R) (L ∘ t) := by
  have e : (fun i => L ∘ restore r R t i) = restore r (L ∘ R) (L ∘ t) :=
    funext fun i => funext (map_restore L r R t i)
  funext j
  simp only [Function.comp_apply,lower,map_sub,map_curl,e]

theorem map_tests (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A)
    (q : Fin 6 → A) (t : Fin 2 → A) :
    L ∘ tests d b q t = tests d (L ∘ b) (L ∘ q) (L ∘ t) := by
  let E := second d b q t
  let G := second d (L ∘ b) (L ∘ q) (L ∘ t)
  have u : (fun i => L ∘ top d b q E i) = top d (L ∘ b) (L ∘ q) G := by
    simp only [top_map,E,map_second,G]
  have v : (fun i => L ∘ transport b E i) = transport (L ∘ b) G := by
    funext i j
    simp only [Function.comp_apply,map_transport,E,map_second,G]
  simp only [tests]
  rw [map_join]
  refine congrArg₂ (fun (x : Fin 11 → B) (y : Fin 45 → B) => Fin.append x y) ?_ ?_
  · rw [← force_map]; exact map_lower L.toLinearMap _ _ _
  · change L ∘ residual _ (top d b q E) (transport b E) =
      residual _ (top d (L ∘ b) (L ∘ q) G) (transport (L ∘ b) G)
    rw [← u,← v]
    exact funext (map_residual L.toLinearMap _ _ _)

def bx (i : Fin 9) : P := X (Fin.castAdd 2 (Fin.castAdd 6 i))
def qx (i : Fin 6) : P := X (Fin.castAdd 2 (Fin.natAdd 9 i))
def tx (i : Fin 2) : P := X (Fin.natAdd 15 i)

def rows (d : Fin 3 → ℂ) : Fin 56 → P := tests d bx qx tx

def point (b : Fin 9 → A) (q : Fin 6 → A) (t : Fin 2 → A) : Fin 17 → A :=
  Fin.append (Fin.append b q) t

theorem eval_rows (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (t : Fin 2 → A) :
    aeval (R := ℂ) (point b q t) ∘ rows d = tests d b q t := by
  let L := aeval (R := ℂ) (point b q t)
  have hb : L ∘ bx = b := by funext i; simp [L,bx,point]
  have hq : L ∘ qx = q := by funext i; simp [L,qx,point]
  have ht : L ∘ tx = t := by funext i; simp [L,tx,point]
  change L ∘ tests d bx qx tx = _
  rw [map_tests,hb,hq,ht]

/-- Necessity holds on every labeled frame, even without generation
or primality. In particular the sign and axis changes cost no input. -/
theorem necessary (F : LabelFrame A) (i : Fin 56) : rows F.d i ∈ F.relations := by
  change (aeval (point F.b F.q (endRead (gradients F))) ∘ rows F.d) i = 0
  rw [eval_rows,tests_actual]

theorem same_ruler (d : Fin 3 → ℂ) (F : LabelFrame A) (e : F.d = d) (i : Fin 56) :
    rows d i ∈ F.relations := e ▸ necessary F i

end
end Ericksen.AppendixJ.Jet
