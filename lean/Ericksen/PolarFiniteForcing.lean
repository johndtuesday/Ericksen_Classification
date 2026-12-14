import Ericksen.PolarPhysicalSections

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Physical forcing in the order curl, forward equilibrium, reciprocal
equilibrium. The last entry uses the reversed phase sign. -/
def polePairForcing (s t : OrbitSection) (Y D : Generator 1) (a : ℝ×ℝ) (L M : ℝ) (x : P) : Sym :=
  ![properSectionCoeff D (D.field t.origin) t.scale t.position x-
    properSectionCoeff Y (Y.field s.origin) s.scale s.position x,
    properRowSource s t Y D a.1 L x,-properRowSource t s D Y a.2 M x]

/-- Finite signed forcing, both symbols and the relative phase have bounded
raw jets through every fixed order on a common pair of regular sections. -/
theorem pole_pair_forcing_jets {B : Set P} (op : IsOpen B) (s t : ℕ→OrbitSection) (Y D : Generator 1)
    (a : ℝ×ℝ) (L M : ℝ) (bs : PoleSectionBounds B s Y) (bt : PoleSectionBounds B t D) (j : ℕ) :
    UniformJets j B (fun n=>properRowSymbol (s n) (t n) Y D) ∧
    UniformJets j B (fun n=>properRowSymbol (t n) (s n) D Y) ∧
    UniformJets j B (fun n=>poleSectionPhase (s n) (t n) Y D) ∧
    UniformJets j B (fun n=>polePairForcing (s n) (t n) Y D a L M) := by
  let S:=proper_ruler_bounds B op s Y bs.positions bs.marks bs.scales bs.speed bs.density
  let T:=proper_ruler_bounds B op t D bt.positions bt.marks bt.scales bt.speed bt.density
  refine ⟨proper_symbol_jets op S T j,proper_symbol_jets op T S j,(T.connection j).sub op (S.connection j),UniformJets.pi op ?_⟩
  intro i;fin_cases i
  · exact (polar_section_curvature_jets op bt j).sub op (polar_section_curvature_jets op bs j)
  · exact proper_source_jets op S T _ _ j
  · exact (proper_source_jets op T S _ _ j).neg op

/-- For the developed raw phase and its original measured symbols the
three finite residuals are exactly the physical zoom times the signed
forcing, at every lifted point at every positive scale and nonzero height. -/
theorem pole_physical_finite_equations {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (P : PoleMatchedDevelopment g) {δ : ℝ} (pd : 0<δ) {h : ℝ} (nh : h≠0) (k : ℤ) (o : V) (x : Phase.P) :
    let Y:=polarRulerGenerator c.material U
    let s:=poleSourceSection δ h
    let t:=polePairedSlice g δ h k o
    let F:=polePairForcing s t Y c.spatial (materialSlopePair (g.frame 0) Y c.spatial) (diagonal d).trace (diagonal d).adjugate.trace
    let b:=poleDevelopedPhase g δ h k
    let A:=poleZoomSymbols g δ h k
    curl (phaseJac b x)=δ*F x 0 ∧ fluxDiv (fun z=>(A z).1) b x=δ*F x 1 ∧ fluxDiv (fun z=>(A z).2) b x=δ*F x 2 := by
  intro Y s t F b A
  obtain ⟨f,j⟩:=pole_physical_pressure_rows g P pd nh k o x
  have beq : b=poleSectionPhase s t Y c.spatial:=pole_paired_phase g pd h k o
  have aeq:=pole_paired_symbols g pd h k o
  change A=_ at aeq
  rw [beq,aeq]
  refine ⟨?_,f,?_⟩
  · have v {s : OrbitSection} {D : Generator 1} (den : (properOrbitReading D s x).density x≠0) :
        properSectionVelocity D (D.field s.origin) s.scale s.position x≠0:=by
      intro zero
      have nz:=(proper_denominators den).1
      rw [polar_section_speed,zero] at nz;simp [dot] at nz
    obtain ⟨sd,td⟩:=pole_paired_densities g P pd h k o x
    have nz:=mul_ne_zero nh (pow_ne_zero 2 (Real.exp_pos (x 0)).ne')
    have law:=proper_phase_curl Y c.spatial (Y.field s.origin) (c.spatial.field t.origin) δ s.position t.position x
      ((pole_source_position_jets (fun _=>δ) (fun _=>h) x 1 2).regular 0 x (mem_ball_self one_pos))
      ((pole_paired_slice_smooth g pd h k o).contDiffAt.of_le (by decide)) (v (sd ▸ nz)) (v (td ▸ nz))
    have eq : poleSectionPhase s t Y c.spatial=fun z=>properConnection c.spatial (c.spatial.field t.origin) δ t.position z-
        properConnection Y (Y.field s.origin) δ s.position z:=by funext z;simp only [poleSectionPhase,proper_reading_connection];rfl
    rw [eq];exact law
  · have rev : poleSectionPhase t s c.spatial Y=fun z=> -poleSectionPhase s t Y c.spatial z:=by funext z;simp [poleSectionPhase]
    change fluxDiv (properRowSymbol t s c.spatial Y) (poleSectionPhase t s c.spatial Y) x=δ*_ at j
    rw [rev,neg_flux_div] at j
    change fluxDiv _ _ x=δ*(-_)
    rw [mul_neg];exact neg_eq_iff_eq_neg.mp j

end
end Ericksen.Plane.Dilation
