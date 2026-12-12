/-
  BADE – the reduction theorem
  ============================

  The BADE conjecture (`Statement.lean`) is reduced to four open statements,
  each written out as a `Prop`.  Nothing here assumes them: they are the
  hypotheses of `BADE_of_open_statements`, which is proved without `sorry`.

  * `BetzCore F ψ ψe uw rw`
      what an existence theorem has to deliver: a Betz flow `F` (irrotational
      outside the sheet, regular `C²` sheet from the edge, uniform loading
      `Δp = 4/9`), its Stokes stream function `ψ` with value `ψe` on the sheet,
      the position of the two sides of the sheet, and a far wake that becomes
      a parallel jet of speed `uw` and radius `rw`.

  * `OpenExistence`   (L1)  some flow satisfies `BetzCore`  (part T9).
  * `OpenLipschitz`   (L2)  for every such flow the speed is bounded on the
                            sheet and near the edge (Lipschitz regularity of `ψ`).
  * `OpenFroude`      (L3)  for every such flow the axial momentum balance
                            `4/9 = u_d (1 - u_w)` holds, `u_d = 2 ψe`.
  * `OpenEdge`        (L4)  for every such flow with bounded speed, the sheet is
                            a Schmidt–Sparenberg spiral at the edge (BADE 2).

  Proved here:
  * `BADE_of_open_statements`  L1 ∧ L2 ∧ L3 ∧ L4 ⇒ the statement of
                               `BADE_conjecture`, together with the jump `8/9`
                               on the sheet, `u_w = 1/3`, `u_d = 2/3`, `r_w = √2`.

  What is known towards L2 and L4 under L2 (all proved, all conditional on the
  hypotheses named there): blow-up limits at the edge exist (`GlobalBlowUp`),
  are weakly harmonic off the limit sheet (`BlowUpEquation`), carry the jump
  `8/9` if the one-sided gradients converge (`BlowUpJump`); an exactly
  logarithmic-spiral sheet admits only the Schmidt–Sparenberg flow
  (`SpiralRigidity`); no cone carries the full jump at the edge (`ACFFunctional`).
-/
import Mathlib
import BADE.Conditional

open Filter Topology Set

namespace BADE

noncomputable section

/-- **What an existence theorem has to deliver.** -/
structure BetzCore (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ) : Prop where
  betz : IsBetzFlow F
  outer_side : ∀ s, 0 < s →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s)
  wake_side : ∀ s, 0 < s →
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)
  stream : IsStreamFunction F ψ ψe
  far_wake : FarWake F uw rw

/-- Bounded speed on the sheet and within distance `δ` of the edge. -/
def SpeedBound (F : Flow) (M δ : ℝ) : Prop :=
  0 < M ∧ 0 < δ ∧
    (∀ s, 0 < s → eucl (F.velPlus s) ≤ M ∧ eucl (F.velMinus s) ≤ M) ∧
    (∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)

/-- **L1 (open): existence.** -/
def OpenExistence : Prop :=
  ∃ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ), BetzCore F ψ ψe uw rw

/-- **L2 (open): Lipschitz regularity.** -/
def OpenLipschitz : Prop :=
  ∀ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ), BetzCore F ψ ψe uw rw →
    ∃ M δ : ℝ, SpeedBound F M δ

/-- **L3 (open): axial momentum balance (Froude).** -/
def OpenFroude : Prop :=
  ∀ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw : ℝ), BetzCore F ψ ψe uw rw →
    (4 / 9 : ℝ) = 2 * ψe * (1 - uw)

/-- **L4 (open): the edge is in the spiral state (BADE 2).** -/
def OpenEdge : Prop :=
  ∀ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw M δ : ℝ), BetzCore F ψ ψe uw rw →
    SpeedBound F M δ → SchmidtSparenbergEdge F

/-- The four inputs give `BADEHypotheses`. -/
theorem BetzCore.toHypotheses {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw M δ : ℝ}
    (C : BetzCore F ψ ψe uw rw) (hS : SpeedBound F M δ)
    (hfr : (4 / 9 : ℝ) = 2 * ψe * (1 - uw)) : BADEHypotheses F ψ ψe uw rw M δ :=
  { betz := C.betz, outer_side := C.outer_side, wake_side := C.wake_side,
    M_pos := hS.1, sheet_speed := hS.2.2.1, δ_pos := hS.2.1,
    edge_speed := hS.2.2.2, stream := C.stream, far_wake := C.far_wake, froude := hfr }

/-- **Reduction theorem.**  The four open statements L1–L4 imply the BADE
conjecture, and in addition the jump `8/9` on the sheet, `u_w = 1/3`,
`u_d = 2/3` and `r_w = √2`. -/
theorem BADE_of_open_statements (h1 : OpenExistence) (h2 : OpenLipschitz)
    (h3 : OpenFroude) (h4 : OpenEdge) :
    ∃ (F : Flow) (ψe uw rw : ℝ),
      (IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
        BoundedAtEdge F ∧ FiniteWakeRadius F) ∧
      (∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) ∧
      uw = 1 / 3 ∧ 2 * ψe = 2 / 3 ∧ rw = Real.sqrt 2 := by
  obtain ⟨F, ψ, ψe, uw, rw, C⟩ := h1
  obtain ⟨M, δ, hS⟩ := h2 F ψ ψe uw rw C
  have H := C.toHypotheses hS (h3 F ψ ψe uw rw C)
  have hedge := h4 F ψ ψe uw rw M δ C hS
  obtain ⟨hjump, -, -, -, huw, hud, hrw, -, -⟩ := BADE_conditional H
  exact ⟨F, ψe, uw, rw, BADE_of_hypotheses H hedge, hjump, huw, hud, hrw⟩

/-- The statement of `BADE_conjecture` (`Statement.lean`) from L1–L4. -/
theorem BADE_conjecture_of_open_statements (h1 : OpenExistence) (h2 : OpenLipschitz)
    (h3 : OpenFroude) (h4 : OpenEdge) :
    ∃ F : Flow, IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
      BoundedAtEdge F ∧ FiniteWakeRadius F := by
  obtain ⟨F, -, -, -, h, -⟩ := BADE_of_open_statements h1 h2 h3 h4
  exact ⟨F, h⟩

end

end BADE
