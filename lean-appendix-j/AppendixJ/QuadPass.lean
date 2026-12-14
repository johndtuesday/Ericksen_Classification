import AppendixJ.QuadForces

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ}

/-- A centered equation with vanishing differential and prescribed quadratic part. -/
structure Starts (a : ℂ) (p : P) (q : (V) → ℂ) : Prop where
  zero : atC a p = 0
  flat : ∀ z, varC a z p = 0
  value : ∀ z, quad a z p = q z

def shift (s u a : ℂ) (i : Fin 3) (z : V) :=
  turn s u a z i (varC a z ∘ lastField (metric s u) bx qx tx i)

def next (s u a : ℂ) (i : Fin 3) (n : ℂ) (q : (V) → ℂ) (z : V) :=
  rate a i*n*q z + polar q z (shift s u a i z)

theorem shift_eq (spec : Angle.Simple s u) (a : ℂ) (i : Fin 3) (z : V) :
    Normal.transverse a (rate a i) (spatial (metric s u) i) z = shift s u a i z :=
  flow_turn spec (Normal.forcing spec a) z i _

theorem propagate (spec : Angle.Simple s u) {n : ℂ} {p : P} {q : (V) → ℂ}
    (g : dilation p = n • p) (h : Starts a p q) (i : Fin 3) :
    Starts a (spatial (metric s u) i p) (next s u a i n q) := by
  have r := along (Normal.forcing spec a) i
  refine ⟨?_,fun z => ?_,fun z => ?_⟩
  · rw [(split_radial a 0 r g).1,h.zero,mul_zero]
  · rw [(split_radial a z r g).2,h.flat,h.flat,mul_zero,add_zero]
  · rw [radial_second a z r g,h.flat,add_zero,shift_eq spec]
    simp only [next,polar,h.value]

theorem Starts.congr {p : P} {q t : (V) → ℂ} (h : Starts a p q) (e : ∀ z, q z = t z) :
    Starts a p t := funext e ▸ h

theorem scale_eq (s u : ℂ) : -labelRatio (metric s u) = Pivot.scale s u := by
  rw [metric_ratio,Pivot.scale,show 1-u = -(u-1) by ring,div_neg,neg_neg]

theorem stage32 (s u : ℂ) :
    condition s u 25 = spatial (metric s u) 2 (seedA s u) := by
  simp [condition,Jet.residual,scale_eq,as_derivative,seedA,dsmul]

theorem stage17 (s u : ℂ) :
    condition s u 10 = spatial (metric s u) 0 (seedB s u) := by
  simp [condition,Jet.residual,scale_eq,as_derivative,seedB,dsmul]

theorem stage28 (s u : ℂ) :
    condition s u 21 = spatial (metric s u) 1 (seedB s u) := by
  simp [condition,Jet.residual,scale_eq,as_derivative,seedB,dsmul,add_assoc,add_comm,add_left_comm]

theorem stage6 (s u : ℂ) : firstList (metric s u) 6 = seedB s u := by
  change lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 10 = _
  dsimp [lower,lowerIndex,curlRows,pairAt,left,right,symbolCurl,labelIndex,
    finProdFinEquiv,labelSymbol,restore,seedB]
  simp only [← scale_eq,show -labelRatio (metric s u)-1 = -(labelRatio (metric s u)+1) by ring, div_neg]
  module

theorem gradeA : dilation (seedA s u) = (3:ℂ) • seedA s u := by
  simp only [seedA,map_add,dsmul,grade_r,smul_add,smul_comm (3:ℂ)]

theorem gradeB : dilation (seedB s u) = (3:ℂ) • seedB s u := by
  simp only [seedB,map_add,dsmul,grade_r,smul_add,smul_comm (3:ℂ)]

theorem grade32 : dilation (condition s u 25) = (4:ℂ) • condition s u 25 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

theorem grade17 : dilation (condition s u 10) = (4:ℂ) • condition s u 10 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

end
end Ericksen.AppendixJ.Quadratic
