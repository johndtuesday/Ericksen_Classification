import Ericksen.MatchedOrbitLengths

namespace Ericksen.OneTwist
open Filter Topology Ericksen.Phase Ericksen.Local
noncomputable section

/-- First variation of a scalar depending on one orbit coordinate. -/
theorem orbit_partial_comp {r : P → ℝ} {w : ℝ → ℝ} {x : P} {d : ℝ}
    (hw : HasDerivAt w d (r x)) (hr : DifferentiableAt ℝ r x) (i : Fin 2) :
    partial₂ i (w ∘ r) x=d*partial₂ i r x := by
  unfold partial₂;rw [(hw.comp_hasFDerivAt x hr.hasFDerivAt).fderiv];rfl

/-- The Gram entries after reading the orbit labels (r,η) in a quotient
whose metric is dr²+w(r)dη². -/
def orbitGram (r η : P → ℝ) (w : ℝ → ℝ) (i j : Fin 2) (x : P) : ℝ :=
  partial₂ i r x*partial₂ j r x + w (r x)*partial₂ i η x*partial₂ j η x

/-- The differentiated Gram identities give the first-kind Christoffel
combination for an arbitrary C² reparametrization of the screw quotient. -/
theorem orbit_gram_first_kind {r η : P → ℝ} {w : ℝ → ℝ} {x : P} {m : ℝ}
    (hr : ContDiffAt ℝ 2 r x) (he : ContDiffAt ℝ 2 η x) (hw : HasDerivAt w m (r x)) (i j k : Fin 2) :
    partial₂ i (orbitGram r η w j k) x + partial₂ j (orbitGram r η w i k) x -
      partial₂ k (orbitGram r η w i j) x =
      (2*partial₂ i (partial₂ j r) x-m*partial₂ i η x*partial₂ j η x)*partial₂ k r x+
      (2*w (r x)*partial₂ i (partial₂ j η) x+
       m*(partial₂ i r x*partial₂ j η x+partial₂ j r x*partial₂ i η x))*partial₂ k η x := by
  have rd:=hr.differentiableAt (by norm_num)
  have wd : DifferentiableAt ℝ (fun y => w (r y)) x := hw.differentiableAt.comp x rd
  have dw (a) : partial₂ a (fun y => w (r y)) x=m*partial₂ a r x := orbit_partial_comp hw rd a
  have grad (a b c : Fin 2) :
      partial₂ a (orbitGram r η w b c) x =
        partial₂ a (partial₂ b r) x*partial₂ c r x+partial₂ b r x*partial₂ a (partial₂ c r) x+
        ((m*partial₂ a r x*partial₂ b η x+w (r x)*partial₂ a (partial₂ b η) x)*partial₂ c η x+
        w (r x)*partial₂ b η x*partial₂ a (partial₂ c η) x) := by
    let f := fun y => partial₂ b r y*partial₂ c r y
    let g := fun y => w (r y)*partial₂ b η y*partial₂ c η y
    have df : DifferentiableAt ℝ f x := (partial_differentiable hr b).mul (partial_differentiable hr c)
    have dg : DifferentiableAt ℝ g x := (wd.mul (partial_differentiable he b)).mul (partial_differentiable he c)
    have add := DFunLike.congr_fun (df.hasFDerivAt.add dg.hasFDerivAt).fderiv (basisVector a)
    change partial₂ a (orbitGram r η w b c) x = partial₂ a f x+partial₂ a g x at add
    rw [add];dsimp only [f,g]
    rw [partial_product (partial_differentiable hr b) (partial_differentiable hr c),
      partial_product (wd.mul (partial_differentiable he b)) (partial_differentiable he c),
      partial_product wd (partial_differentiable he b),dw]
  rw [grad,grad,grad,mixed_partials hr j i,mixed_partials hr k i,mixed_partials hr k j,
    mixed_partials he j i,mixed_partials he k i,mixed_partials he k j]
  ring

/-- Orthogonality and the two nonzero coordinate lengths invert the radial
row of the metric, without a choice of angular chart orientation. -/
theorem orbit_radial_projection {rt rx et ex w E F A B : ℝ} (nzE : E≠0) (nzF : F≠0)
    (tt : rt*rt+w*et*et=E) (xx : rx*rx+w*ex*ex=F) (cross : rt*rx+w*et*ex=0) :
    A=rt/E*(A*rt+B*et)+rx/F*(A*rx+B*ex) := by
  field_simp [nzE,nzF]
  rw [←tt,←xx]
  linear_combination -(A*(rt*rx-w*et*ex)+B*(rt*ex+rx*et))*cross

/-- Orthogonal measurements of a quotient chart give the three actual
Christoffel corrections for the radial scalar r. -/
theorem orbit_radial_connection {r η E F : P → ℝ} {w : ℝ → ℝ} {x : P} {m : ℝ}
    (hr : ContDiffAt ℝ 2 r x) (he : ContDiffAt ℝ 2 η x) (hw : HasDerivAt w m (r x))
    (nzE : E x≠0) (nzF : F x≠0)
    (tt : orbitGram r η w 0 0 =ᶠ[𝓝 x] E) (xx : orbitGram r η w 1 1 =ᶠ[𝓝 x] F)
    (cross : orbitGram r η w 0 1 =ᶠ[𝓝 x] fun _ => 0) :
    (2*partial₂ 0 (partial₂ 0 r) x-m*(partial₂ 0 η x)^2 =
      partial₂ 0 r x/E x*partial₂ 0 E x-partial₂ 1 r x/F x*partial₂ 1 E x) ∧
    (2*partial₂ 1 (partial₂ 1 r) x-m*(partial₂ 1 η x)^2 =
      -partial₂ 0 r x/E x*partial₂ 0 F x+partial₂ 1 r x/F x*partial₂ 1 F x) ∧
    (2*partial₂ 0 (partial₂ 1 r) x-m*partial₂ 0 η x*partial₂ 1 η x =
      partial₂ 0 r x/E x*partial₂ 1 E x+partial₂ 1 r x/F x*partial₂ 0 F x) := by
  have rev : orbitGram r η w 1 0 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [cross] with y hy
    dsimp only [orbitGram] at hy ⊢;linear_combination hy
  have off (i : Fin 2) : partial₂ i (fun _ : P => (0:ℝ)) x=0 := by simp [partial₂]
  have proj (i j : Fin 2) := orbit_radial_projection
    (A:=2*partial₂ i (partial₂ j r) x-m*partial₂ i η x*partial₂ j η x)
    (B:=2*w (r x)*partial₂ i (partial₂ j η) x+
      m*(partial₂ i r x*partial₂ j η x+partial₂ j r x*partial₂ i η x))
    nzE nzF tt.self_of_nhds xx.self_of_nhds cross.self_of_nhds
  have calcEntry (i j : Fin 2) := by
    have e:=proj i j
    rw [←orbit_gram_first_kind hr he hw i j 0,←orbit_gram_first_kind hr he hw i j 1] at e
    exact e
  have h₁:=calcEntry 0 0
  have h₂:=calcEntry 1 1
  have h₃:=calcEntry 0 1
  simp only [partial_germ tt,partial_germ xx,partial_germ cross,partial_germ rev,off] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩

end
end Ericksen.OneTwist
