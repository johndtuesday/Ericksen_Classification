import AppendixJ.JetRows

namespace Ericksen.AppendixJ.Jet
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Six rows of the solution operator for HW = K. Only these entries
are needed to differentiate the two terminal readings. -/
def terminal (r : ℂ) (B : Fin 3 → Fin 27 → M) (C : Fin 3 → Fin 6 → M)
    (i : Fin 3) (j : Fin 2) : M :=
  let h := -r
  match i.val,j.val with
  | 0,0 => B 0 7 + B 0 9 + (-1 : ℂ) • B 0 17 + C 0 2 + (-(h - 1)/(2*h) : ℂ) • B 1 2 + (-1/2 : ℂ) • B 1 4
  | 0,1 => (-2/h : ℂ) • B 0 3 + (-2/h : ℂ) • B 0 7 + (-2/h : ℂ) • B 1 14 + (2/h : ℂ) • B 0 17 + (2/h : ℂ) • C 0 3
  | 1,0 => (-1/(2*(h - 1)) : ℂ) • B 0 4 + B 1 9 + (-1 : ℂ) • B 1 17 + (-1 : ℂ) • C 0 1 + C 0 5 + B 0 26
  | 1,1 => (-2/h : ℂ) • B 0 26 + (2/h : ℂ) • B 1 17 + (-2/h : ℂ) • C 0 5
  | 2,0 => (-1 : ℂ) • B 2 17 + (-1 : ℂ) • C 1 1 + (-1 : ℂ) • B 0 25 + C 1 5 + B 2 9
  | 2,1 => (2/h : ℂ) • B 0 25 + (1/h^2 : ℂ) • B 0 11 + (-2/h : ℂ) • C 1 5 + (2/h : ℂ) • B 2 17
  | _,_ => 0

theorem map_terminal (L : M →ₗ[ℂ] N) (r : ℂ) (B : Fin 3 → Fin 27 → M)
    (C : Fin 3 → Fin 6 → M) (i j) :
    L (terminal r B C i j) = terminal r (fun k => L ∘ B k) (fun k => L ∘ C k) i j := by
  fin_cases i <;> fin_cases j <;> simp [terminal]

theorem terminal_image {r : ℂ} (nr : r ≠ 0) (ng : r+1 ≠ 0)
    (W : Fin 3 → Fin 3 → Fin 6 → M) (i : Fin 3) (j : Fin 2) :
    terminal r (fun k => curlRows r (W k)) (skew W) i j = endRead (W i) j := by
  have nd : -r-1 ≠ 0 := by rw [show -r-1 = -(r+1) by ring]; exact neg_ne_zero.mpr ng
  fin_cases i <;> fin_cases j <;>
    dsimp [terminal,curlRows,pairAt,left,right,skew,symbolCurl,labelIndex,labelSymbol,
      endRead,finProdFinEquiv]
  all_goals match_scalars <;> field_simp [nr,ng,nd] <;> ring

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def lastField (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A) (t : Fin 2 → A) :=
  let E := second d b q t
  terminal (labelRatio d) (top d b q E) (transport b E)

theorem map_last (L : A →ₐ[ℂ] B) (d : Fin 3 → ℂ) (b : Fin 9 → A) (q : Fin 6 → A)
    (t : Fin 2 → A) (i j) :
    L (lastField d b q t i j) = lastField d (L ∘ b) (L ∘ q) (L ∘ t) i j := by
  let E := second d b q t
  let G := second d (L ∘ b) (L ∘ q) (L ∘ t)
  have u : (fun i => L ∘ top d b q E i) = top d (L ∘ b) (L ∘ q) G := by
    simp only [top_map,E,map_second,G]
  have v : (fun i => L ∘ transport b E i) = transport (L ∘ b) G := by
    funext i j
    simp only [Function.comp_apply,map_transport,E,map_second,G]
  change _ = terminal _ (top d (L ∘ b) (L ∘ q) G) (transport (L ∘ b) G) i j
  rw [← u,← v]
  exact map_terminal L.toLinearMap (labelRatio d) (top d b q E) (transport b E) i j

theorem last_actual (F : LabelFrame A) (i j) :
    lastField F.d F.b F.q (endRead (gradients F)) i j = F.D i (endRead (gradients F) j) := by
  simp only [lastField,second_actual,top_actual,skew_actual]
  rw [terminal_image F.simple_ratio.1 F.simple_ratio.2]
  fin_cases j <;> rfl

end
end Ericksen.AppendixJ.Jet
