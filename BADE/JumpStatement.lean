/-
BADE: the jump condition 8/9 for the blow-up limit, as a CONJECTURE.

This file contains one theorem whose proof is `sorry`.  Nothing here is proved.
Like `Statement.lean` and `AdiabaticStatement.lean` it is deliberately NOT imported by
`BADE.lean`.  What is proved is in `BlowUpJump.lean`:
  * the jump `(8/9) r²` holds at every scale (`rescaled_sheet_jump`);
  * it passes to the limit if the one-sided gradients converge
    (`blowUp_jump_of_convergence`).

`blowUp_jump_conjecture`.  Under the hypotheses of `blowUp_spiral_exists` and the two
position hypotheses of `sheet_jump_psi` (the `+` side of the sheet is connected to
upstream infinity, the `-` side is fluid that has passed the disc), every sequence
`ρₙ → 0⁺` has a subsequence along which the rescaled stream functions converge to some
`Ψ₀` that vanishes on a logarithmic spiral `P(r) = r (cos a, sin a)`,
`a = α₀ - σ ln r`, `σ = ±1`, and across that spiral the one-sided limits of `|∇Ψ₀|²`
along the normal `N(r)` exist and differ by `8/9` in absolute value.

The orientation of the jump (which side is larger) is left open in the statement.
The missing ingredient is non-degeneracy of `ψ` at the sheet together with `C¹`
convergence of the rescaled stream functions up to the sheet from both sides.
-/
import BADE.BlowUpJump

open Filter Topology Set

namespace BADE

noncomputable section

/-- The point of the limit spiral at distance `r`. -/
def spiralPt (α₀ σ r : ℝ) : ℝ × ℝ :=
  (r * Real.cos (α₀ - σ * Real.log r), r * Real.sin (α₀ - σ * Real.log r))

/-- A normal of the limit spiral at distance `r` (the tangent `dP/dr` turned by a right
angle). -/
def spiralNormal (α₀ σ r : ℝ) : ℝ × ℝ :=
  (-(Real.sin (α₀ - σ * Real.log r) - σ * Real.cos (α₀ - σ * Real.log r)),
    Real.cos (α₀ - σ * Real.log r) + σ * Real.sin (α₀ - σ * Real.log r))

theorem blowUp_jump_conjecture {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    (hSS : SchmidtSparenbergEdge F)
    (hplus : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hminus : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (Ψ₀ : ℝ × ℝ → ℝ) (α₀ σ : ℝ), StrictMono τ ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ (τ n)) X) atTop (𝓝 (Ψ₀ X))) ∧
      (∀ r, 0 < r → Ψ₀ (spiralPt α₀ σ r) = 0) ∧
      ∀ r, 0 < r → ∃ Gp Gm : ℝ,
        Tendsto (fun ε : ℝ => psiGradSq Ψ₀ (spiralPt α₀ σ r + ε • spiralNormal α₀ σ r))
          (𝓝[>] 0) (𝓝 Gp) ∧
        Tendsto (fun ε : ℝ => psiGradSq Ψ₀ (spiralPt α₀ σ r + ε • spiralNormal α₀ σ r))
          (𝓝[<] 0) (𝓝 Gm) ∧
        |Gp - Gm| = 8 / 9 := by
  sorry

end

end BADE
