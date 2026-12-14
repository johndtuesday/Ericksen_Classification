import Ericksen.PolarMeasuredRows

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Relative connection on two finite orbit sections using their actual
proper velocities and their own horizontal coordinate derivatives. -/
def poleSectionPhase (s t : OrbitSection) (Y D : Generator 1) (x : P) : P :=
  (properOrbitReading D t x).connection x-(properOrbitReading Y s x).connection x

/-- Geometric controls on one family of planar sections. Signed volume may
be negative, but its absolute value and the squared speed stay above zero. -/
structure PoleSectionBounds (U : Set P) (s : ℕ→OrbitSection) (Y : Generator 1) : Prop where
  positions : ∀ k,UniformJets k U (fun n=>(s n).position)
  marks : ∃ B : ℝ,0≤B ∧ ∀ n,‖Y.field (s n).origin‖≤B
  scales : ∃ B : ℝ,0≤B ∧ ∀ n,‖(s n).scale‖≤B
  speed : Separated U (fun n x=>(properOrbitReading Y (s n) x).speed x)
  density : Separated U (fun n x=>(properOrbitReading Y (s n) x).density x)

/-- Read the squared speed of a proper orbit section as a Cartesian dot
product of its affine velocity at the restored physical point. -/
theorem polar_section_speed (Y : Generator 1) (s : OrbitSection) (x : P) :
    (properOrbitReading Y s x).speed x=
      let v:=properSectionVelocity Y (Y.field s.origin) s.scale s.position x;dot v v := by
  simp [OrbitSection.speed,properOrbitReading,OrbitSection.velocity,Generator.field]

/-- All derivatives of the curl source on a regular section follow from
the measured positions, velocities and reciprocal speed floor. -/
theorem polar_section_curvature_jets {U : Set P} (op : IsOpen U) {s : ℕ→OrbitSection} {Y : Generator 1}
    (bounds : PoleSectionBounds U s Y) (k : ℕ) :
    UniformJets k U (fun n=>properSectionCoeff Y (Y.field (s n).origin) (s n).scale (s n).position) := by
  apply (proper_connection_jets op Y _ _ _ k (bounds.positions (k+1)) bounds.marks bounds.scales ?_).2
  simpa only [←polar_section_speed] using bounds.speed

/-- A pair of realized physical sections supplies the raw three-equation
patch. Both divergence sources are computed with their own pressure and trace.
The reciprocal pressure source has the opposite sign for the common phase. -/
theorem polar_realized_section_rows {U : Set P} (op : IsOpen U) (s t : ℕ→OrbitSection)
    (Y D : Generator 1) (kp km L M : ℝ) (a₀ c₀ : Sym)
    (bs : PoleSectionBounds U s Y) (bt : PoleSectionBounds U t D)
    (sc : ∀ n,(t n).scale=(s n).scale) (nz : ∀ n,(s n).scale≠0)
    (physical : ∀ n,∃ ch : Chart,properSectionRealization U (s n) (t n) Y D kp km L M ch)
    (first : ∀ x∈U,Tendsto (fun n=>properRowSymbol (s n) (t n) Y D x) atTop (𝓝 a₀))
    (second : ∀ x∈U,Tendsto (fun n=>properRowSymbol (t n) (s n) D Y x) atTop (𝓝 c₀)) :
    let F:=fun n x=>(![properSectionCoeff D (D.field (t n).origin) (t n).scale (t n).position x-
      properSectionCoeff Y (Y.field (s n).origin) (s n).scale (s n).position x,
      properRowSource (s n) (t n) Y D kp L x,-properRowSource (t n) (s n) D Y km M x]:Sym)
    PolarRawRows U (fun n=>poleSectionPhase (s n) (t n) Y D)
      (fun n=>properRowSymbol (s n) (t n) Y D) (fun n=>properRowSymbol (t n) (s n) D Y) F
      (fun n=>(s n).scale) a₀ c₀ := by
  let S:=proper_ruler_bounds U op s Y bs.positions bs.marks bs.scales bs.speed bs.density
  let T:=proper_ruler_bounds U op t D bt.positions bt.marks bt.scales bt.speed bt.density
  refine ⟨?_,first,second,?_⟩
  · intro k
    refine ⟨proper_symbol_jets op S T k,proper_symbol_jets op T S k,(T.connection k).sub op (S.connection k),UniformJets.pi op ?_⟩
    intro i;fin_cases i
    · exact (polar_section_curvature_jets op bt k).sub op (polar_section_curvature_jets op bs k)
    · exact proper_source_jets op S T kp L k
    · exact (proper_source_jets op T S km M k).neg op
  · intro n x hx
    have den {v : ℕ→OrbitSection} {E : Generator 1} (h : PoleSectionBounds U v E) (y) (hy : y∈U) :
        (properOrbitReading E (v n) y).density y≠0:=by
      obtain ⟨d,pd,low⟩:=h.density;exact abs_pos.mp (pd.trans_le (low n y hy))
    have vel {v : ℕ→OrbitSection} {E : Generator 1} (h : PoleSectionBounds U v E) :
        properSectionVelocity E (E.field (v n).origin) (v n).scale (v n).position x≠0:=by
      intro z;obtain ⟨d,pd,low⟩:=h.speed;have atx:=low n x hx
      change d≤|(properOrbitReading E (v n) x).speed x| at atx
      rw [polar_section_speed] at atx;simp [z,dot] at atx;linarith
    obtain ⟨ch,realized⟩:=physical n
    obtain ⟨f,g⟩:=proper_paired_rows U op (s n) (t n) Y D kp km L M ch realized (sc n) (nz n)
      (fun y hy=>⟨(bs.positions 2).regular n y hy,(bt.positions 2).regular n y hy⟩)
      (fun y hy=>⟨den bs y hy,den bt y hy⟩) hx
    refine ⟨?_,f,?_⟩
    · have X:=proper_phase_curl Y D (Y.field (s n).origin) (D.field (t n).origin) (s n).scale
        (s n).position (t n).position x ((bs.positions 2).regular n x hx) ((bt.positions 2).regular n x hx)
        (vel bs) (sc n ▸ vel bt)
      have eq : poleSectionPhase (s n) (t n) Y D=fun z=>
          properConnection D (D.field (t n).origin) (s n).scale (t n).position z-
          properConnection Y (Y.field (s n).origin) (s n).scale (s n).position z:=by
        funext z;simp only [poleSectionPhase,proper_reading_connection,sc n]
      rw [eq];simpa only [sc n,properSectionCoeff,cons_val_zero] using X
    · let v:=poleSectionPhase (s n) (t n) Y D
      have rev : poleSectionPhase (t n) (s n) D Y=fun x=> -v x:=by funext y;simp [v,poleSectionPhase]
      change fluxDiv _ (poleSectionPhase (t n) (s n) D Y) x=(t n).scale*properRowSource (t n) (s n) D Y km M x at g
      rw [rev,neg_flux_div,sc n] at g
      change fluxDiv _ v x=(s n).scale*(-_)
      rw [mul_neg];exact neg_eq_iff_eq_neg.mp g

end
end Ericksen.Plane.Dilation
