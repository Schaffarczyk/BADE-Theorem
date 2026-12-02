/-
BADE: summary for the Betz disc (pressure drop 4/9, i.e. V_out² - V_in² = 8/9).
Collects what is proved about the edge (conditional on the edge state being the
Schmidt–Sparenberg spiral) and about the far wake (conditional on existence of the flow).
-/
import BADE.SchmidtSparenberg
import BADE.PowerLawUniqueness
import BADE.MomentumTheory

open Complex

namespace BADE

noncomputable section

/-- Outer speed of the Schmidt–Sparenberg edge flow for the Betz disc. -/
def betzV : ℝ := ssSpeed (8 / 9)

lemma betzV_nonneg : 0 ≤ betzV := ssSpeed_nonneg _

/-- `V_out² = (8/9) / (1 - e^{-2π})`  (numerically `V_out ≈ 0.9437`). -/
theorem betzV_sq : betzV ^ 2 = (8 / 9) / (1 - Real.exp (-(2 * Real.pi))) :=
  ssSpeed_sq (by norm_num)

/-- `V_in² = (8/9) / (e^{2π} - 1)`  (numerically `V_in ≈ 0.0408`). -/
theorem betzVin_sq :
    (Real.exp (-Real.pi) * betzV) ^ 2 = (8 / 9) / (Real.exp (2 * Real.pi) - 1) := by
  rw [mul_pow, betzV_sq]
  have he : Real.exp (-Real.pi) ^ 2 = Real.exp (-(2 * Real.pi)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hinv : Real.exp (-(2 * Real.pi)) = (Real.exp (2 * Real.pi))⁻¹ := Real.exp_neg _
  have hpos : 0 < Real.exp (2 * Real.pi) := Real.exp_pos _
  have h1 : 1 < Real.exp (2 * Real.pi) := by
    simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 2 * Real.pi by positivity)
  have h2 : Real.exp (2 * Real.pi) - 1 ≠ 0 := by linarith
  have h3 : 1 - (Real.exp (2 * Real.pi))⁻¹ ≠ 0 := by
    have : (Real.exp (2 * Real.pi))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  rw [he, hinv]
  field_simp

/-- **Edge of the Betz disc, Schmidt–Sparenberg state.**
For the flow `q̄ = ssVel betzV` on the plane cut along the spiral `ρ = e^{-θ}`:

1. both sides of the sheet are streamlines;
2. the speed is `betzV` on the outer side and `e^{-π} betzV` on the wake side, at every
   distance from the edge;
3. the dynamic condition `V_out² - V_in² = 8/9` holds at every point of the sheet;
4. the velocity is bounded by `betzV` in the whole cut plane, arbitrarily close to the edge;
5. the sheet strength is the constant `(1 + e^{-π}) betzV`. -/
theorem betz_edge_schmidtSparenberg :
    (∀ ξ : ℝ, (ssPot betzV (sheet ξ)).im = 0 ∧ (ssPot betzV (sheet ξ + 2 * Real.pi * I)).im = 0) ∧
    (∀ ξ : ℝ, ‖ssVel betzV (sheet ξ)‖ = betzV ∧
        ‖ssVel betzV (sheet ξ + 2 * Real.pi * I)‖ = Real.exp (-Real.pi) * betzV) ∧
    (∀ ξ : ℝ, ‖ssVel betzV (sheet ξ)‖ ^ 2
        - ‖ssVel betzV (sheet ξ + 2 * Real.pi * I)‖ ^ 2 = 8 / 9) ∧
    (∀ L ∈ strip, ‖ssVel betzV L‖ ≤ betzV) ∧
    (∀ ξ : ℝ, ‖ssVel betzV (sheet ξ) - ssVel betzV (sheet ξ + 2 * Real.pi * I)‖
        = (1 + Real.exp (-Real.pi)) * betzV) :=
  ⟨fun ξ => ⟨streamline_outer _ ξ, streamline_wake _ ξ⟩,
   fun ξ => ⟨speed_outer betzV_nonneg ξ, speed_wake betzV_nonneg ξ⟩,
   fun ξ => bernoulli_jump (by norm_num) ξ,
   fun _ hL => (speed_bounds betzV_nonneg hL).2,
   fun ξ => sheet_strength betzV_nonneg ξ⟩

end

end BADE
