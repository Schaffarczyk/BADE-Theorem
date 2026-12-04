/-
BADE.adiabatic: the adiabatic law of the slowly turning spiral, as CONJECTURES.

This file contains two theorems whose proofs are `sorry`.  Nothing here is proved.
Like `Statement.lean` it is deliberately NOT imported by `BADE.lean`.
What is proved about the law is in `Adiabatic.lean`.

1. `adiabatic_inner_conjecture` (limit form).
   For the plane inner problem (a sheet from the origin to infinity, velocity
   analytic off it, tangent to it on both sides, jump `λ²` of the squared speed,
   bounded velocity): if the turning rate `B = -dθ_s/d ln ρ` is eventually positive
   and tends to zero far from the edge, then `(dB/d ln ρ) / B³ → -2`.

2. `adiabatic_betz_conjecture` (range form).
   The Betz flow exists and there are `0 < c₁ < c₂` such that for `c₁ < ρ < c₂` its
   sheet is a spiral about the edge with turning rate `B > 0` and
   `|B'/B³ + 2| ≤ 12 B²`.
   On a fixed range a statement "up to `O(B²)`" has no content without a constant.
   The constant 12 is the correction `c ≈ 11.5` of the first-order formula, rounded
   up (numerical solution of the inner problem: 10.5 to 11; tanh law: 13.2).
   Expected range: about `10⁻¹² < ρ < 10⁻²`.
-/
import BADE.FlowDefs
import BADE.Adiabatic

open Filter Topology Set Complex

namespace BADE

noncomputable section

/-- The sheet of the inner problem in polar form: the point at `ξ = ln ρ` with
polar angle `Θ ξ`. -/
def innerSheet (Θ : ℝ → ℝ) (ξ : ℝ) : ℂ := cexp ((ξ : ℂ) + (Θ ξ : ℂ) * I)

/-- **The plane inner problem.**  `q = u - iv` is the conjugate velocity, `Θ` the
polar angle of the sheet as a function of `ξ = ln ρ`, `qP`, `qM` the limits of `q`
on the two sides of the sheet. -/
structure IsInnerSolution (lam2 : ℝ) (Θ : ℝ → ℝ) (q : ℂ → ℂ) (qP qM : ℝ → ℂ) : Prop where
  /-- the sheet is a simple `C²` curve from the origin to infinity -/
  smooth : ContDiff ℝ 2 Θ
  simple : Function.Injective (innerSheet Θ)
  /-- the flow is analytic off the sheet -/
  analytic : DifferentiableOn ℂ q (range (innerSheet Θ) ∪ {0})ᶜ
  /-- one-sided limits on the sheet, along the normal `i · tangent` -/
  limP : ∀ ξ, Tendsto (fun ε : ℝ => q (innerSheet Θ ξ + ε * (I * deriv (innerSheet Θ) ξ)))
    (𝓝[>] 0) (𝓝 (qP ξ))
  limM : ∀ ξ, Tendsto (fun ε : ℝ => q (innerSheet Θ ξ + ε * (I * deriv (innerSheet Θ) ξ)))
    (𝓝[<] 0) (𝓝 (qM ξ))
  /-- the velocity `conj q` is tangent to the sheet on both sides -/
  tangentP : ∀ ξ, (qP ξ * deriv (innerSheet Θ) ξ).im = 0
  tangentM : ∀ ξ, (qM ξ * deriv (innerSheet Θ) ξ).im = 0
  /-- Bernoulli: the squared speed jumps by `λ²` -/
  jump : ∀ ξ, |‖qP ξ‖ ^ 2 - ‖qM ξ‖ ^ 2| = lam2
  /-- the velocity is bounded -/
  bounded : ∃ M : ℝ, ∀ z ∈ (range (innerSheet Θ) ∪ {0})ᶜ, ‖q z‖ ≤ M

/-- **Adiabatic law for the inner problem — CONJECTURE, not proved.** -/
theorem adiabatic_inner_conjecture {lam2 : ℝ} {Θ : ℝ → ℝ} {q : ℂ → ℂ} {qP qM : ℝ → ℂ}
    (hlam : 0 < lam2) (h : IsInnerSolution lam2 Θ q qP qM)
    (hpos : ∀ᶠ ξ in atTop, 0 < -deriv Θ ξ)
    (hzero : Tendsto (fun ξ => -deriv Θ ξ) atTop (𝓝 0)) :
    Tendsto (fun ξ => deriv (fun η => -deriv Θ η) ξ / (-deriv Θ ξ) ^ 3) atTop (𝓝 (-2)) := by
  sorry

/-- For `c₁ < ρ < c₂` the sheet of `F` is a spiral about the edge with polar angle
`Θ (ln ρ)`, turning rate `B = -Θ' > 0`, and `|B'/B³ + 2| ≤ c B²`. -/
def AdiabaticOnRange (F : Flow) (c₁ c₂ c : ℝ) : Prop :=
  ∃ Θ : ℝ → ℝ, ContDiffOn ℝ 2 Θ (Ioo (Real.log c₁) (Real.log c₂)) ∧
    (∀ s, 0 < s → c₁ < rho (F.sheet s) → rho (F.sheet s) < c₂ →
      F.sheet s - edgePt =
        (rho (F.sheet s) * Real.cos (Θ (Real.log (rho (F.sheet s)))),
         rho (F.sheet s) * Real.sin (Θ (Real.log (rho (F.sheet s)))))) ∧
    ∀ ξ ∈ Ioo (Real.log c₁) (Real.log c₂), 0 < -deriv Θ ξ ∧
      |deriv (fun η => -deriv Θ η) ξ / (-deriv Θ ξ) ^ 3 + 2| ≤ c * (-deriv Θ ξ) ^ 2

/-- **Adiabatic law for the Betz vortex sheet — CONJECTURE, not proved.** -/
theorem adiabatic_betz_conjecture :
    ∃ F : Flow, IsBetzFlow F ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ AdiabaticOnRange F c₁ c₂ 12 := by
  sorry

end

end BADE
