import AppendixJ.RadixForce
import AppendixJ.JetStill

namespace Ericksen.AppendixJ.Radix
open MvPolynomial Jet
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def tangent (d : Fin 3 → ℂ) (b x : Fin 9 → ℂ) (y : Fin 6 → ℂ) (t : Fin 2 → ℂ) :=
  let r := labelRatio d
  let Y := velocity d b x y
  let R := reaction d b x y
  let E := restore r R t
  Fin.append (lower r R t)
    (residual r (fun i => reaction d b (Y i) (E i)) (transport b E))

def db (k : Fin 17) (i : Fin 9) : ℂ := if Fin.castAdd 2 (Fin.castAdd 6 i) = k then 1 else 0
def dq (k : Fin 17) (i : Fin 6) : ℂ := if Fin.castAdd 2 (Fin.natAdd 9 i) = k then 1 else 0
def dt (k : Fin 17) (i : Fin 2) : ℂ := if Fin.natAdd 15 i = k then 1 else 0

def direct (d : Fin 3 → ℂ) (b : Fin 9 → ℂ) : Matrix (Fin 56) (Fin 17) ℂ :=
  Matrix.of fun i k => tangent d b (db k) (dq k) (dt k) i

attribute [local irreducible] reaction velocity forceAt second matrixAt

theorem direct_column {d : Fin 3 → ℂ} {b : Fin 9 → ℂ} (still : labelJet d b 0 = 0)
    (k : Fin 17) : column d b k = tangent d b (db k) (dq k) (dt k) := by
  let w := point b (0 : Fin 6 → ℂ) (0 : Fin 2 → ℂ)
  let L := slope w k
  have hb : aeval (R := ℂ) w ∘ bx = b := by funext i; simp [w,point,bx]
  have hq : aeval (R := ℂ) w ∘ qx = 0 := by funext i; simp [w,point,qx]
  have x : L ∘ bx = db k := by funext i; simp only [L,Function.comp_apply,bx,slope_variable,db]
  have y : L ∘ qx = dq k := by funext i; simp only [L,Function.comp_apply,qx,slope_variable,dq]
  have t : L ∘ tx = dt k := by funext i; simp only [L,Function.comp_apply,tx,slope_variable,dt]
  have Y (i) : L ∘ labelJet d bx qx i = velocity d b (db k) (dq k) i := by
    rw [(slope_rule w k).first,hb,x,y]
  have R := (slope_rule w k).forcing_rule bx qx hb hq still
  rw [x,y] at R
  have E (i) : L ∘ second d bx qx tx i =
      restore (labelRatio d) (reaction d b (db k) (dq k)) (dt k) i := by
    rw [← R,← t]
    unfold second
    exact funext (map_restore L _ _ _ _)
  dsimp only [L,w] at Y E t
  dsimp only [w] at R
  simp only [column,tangent,map_lower,R,t,Y,E,at_forcing still]

theorem direct_matrix {s u v w : ℂ} (sp : SimpleRuler s 1 u)
    (null : jointNullCenter s u ![1,v,w]) :
    matrixAt ![s,1,u] (heisenbergState v w) = direct ![s,1,u] (centerHead v w) := by
  rw [center_matrix sp null]
  ext i k : 2
  exact congrFun (direct_column (still_jet sp null) k) i

end
end Ericksen.AppendixJ.Radix
