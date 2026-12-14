import AppendixJ.RadixLayers
import AppendixJ.RadixTangent
import AppendixJ.RadixBack
import AppendixJ.RadixLast

namespace Ericksen.AppendixJ.Radix
open Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {s h u : ℝ} {v w : ℂ} (ok : Domain s h u)
    (hv : v^2 = (h:ℂ)-1) (hw : w^2 = -(h:ℂ))
include ok hv hw

attribute [local irreducible] velocity reaction stepY stepR backBlock restore
  lowStep lastBlock Jet.residual

theorem read_assembly {a : Fin 9 → Four} {b : Fin 6 → Four} {c : Fin 2 → Four}
    {x : Fin 9 → ℂ} {y : Fin 6 → ℂ} {t : Fin 2 → ℂ}
    (ha : ∀ i, read4 h u v w (a i) = x i) (hb : ∀ i, read4 h u v w (b i) = y i)
    (hc : ∀ i, read4 h u v w (c i) = t i) (i) :
    read4 h u v w (assemble a b c i) =
      weight s h u ^ multiplicity i * tangent (ascending s u) (centerHead v w) x y t i := by
  let D := weight s h u
  let F := read4 h u v w
  let Y := stepY a b
  let R := stepR a b
  let E := backBlock R (fun j => times (.pow c1 2) (c j))
  let z := centerHead v w
  let d := ascending s u
  let Y' := velocity d z x y
  let R' := reaction d z x y
  let E' := restore (-(h:ℂ)) R' t
  have ax (j) : F (a j) = 1*x j := by rw [one_mul]; exact ha j
  have by' (j) : F (b j) = 1*y j := by rw [one_mul]; exact hb j
  have vr (j) : F (R j) = D^2 * R' j := by
    simpa only [mul_one] using read_r ok hv hw ax by' j
  have tc (j) : F (times (.pow c1 2) (c j)) = D^2 * t j := by
    simp only [F,read_times,val_pow,den1 ok,mul_one,hc,D]
  have ve (p j) : F (E p j) = D^3 * E' p j := by
    have e := read_back ok vr tc p j
    rw [show weight s h u * D^2 = D^3 by change D * D^2 = _; ring] at e
    exact e
  have vy (p j) : F (times (.pow c1 2) (Y p j)) = D^3 * Y' p j := by
    simp only [F,Y,read_times,val_pow,den1 ok,mul_one,read_y ok hv hw ax by']
    change D^2*(D * Y' p j) = _
    ring
  have vb (p j) : F (stepR (fun k => times (.pow c1 2) (Y p k)) (E p) j) =
      D^5 * reaction d z (Y' p) (E' p) j := by
    have e := read_r ok hv hw (vy p) (ve p) j
    rw [show weight s h u^2 * D^3 = D^5 by change D^2 * D^3 = _; ring] at e
    exact e
  have vc (p j) : F (times (.pow c1 2) (flow E p j)) = D^5 * transport z E' p j := by
    unfold F
    rw [read_times,val_pow,den1 ok,mul_one,
      read_flow hv hw ve]
    change D^2*(D^3 * transport z E' p j) = _
    ring
  simp only [assemble,tangent,ratio ok,multiplicity]
  induction i using @Fin.addCases 11 45 with
  | left i =>
    simp only [Fin.append_left,lowStep,read_minus,read_times,val_pow,den1 ok,mul_one,
      lower]
    change D^2*F (R (lowerIndex i)) - F (curlStep E (lowerIndex i)) =
      D^4 * (R' (lowerIndex i) - curlRows (-(h:ℂ)) E' (lowerIndex i))
    rw [vr]
    unfold F
    rw [read_curl ok ve]
    change D^2*(D^2 * R' (lowerIndex i)) - D*D^3 * curlRows (-(h:ℂ)) E' (lowerIndex i) = _
    ring
  | right i =>
    simp only [Fin.append_right]
    have e := read_last ok vb vc i
    rw [show weight s h u * D^5 = D^6 by change D * D^5 = _; ring] at e
    exact e

omit ok hv hw in
theorem unit_input (h u : ℝ) (v w : ℂ) (k i : Fin 17) :
    read4 h u v w (unitInput k i) = if i = k then 1 else 0 := by
  by_cases e : i = k <;> simp [unitInput,e,read_inject]

theorem raw_entry (k i) :
    read4 h u v w (raw k i) = weight s h u ^ multiplicity i *
      direct (ascending s u) (centerHead v w) i k :=
  read_assembly ok hv hw (x := db k) (y := dq k) (t := dt k)
    (fun _ => unit_input _ _ _ _ _ _) (fun _ => unit_input _ _ _ _ _ _)
    (fun _ => unit_input _ _ _ _ _ _) i

end
end Ericksen.AppendixJ.Radix
