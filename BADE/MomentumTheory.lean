/-
BADE, building block 3: the far wake of the uniformly loaded actuator disc.

Conditional statement (one-dimensional momentum theory, Rankine–Froude).  The three
hypotheses are the integral balances of a steady, inviscid, axisymmetric flow of density 1
with free stream `u = 1`, *provided* such a flow exists and its wake becomes a parallel
jet at ambient pressure far downstream:

* `hB`  Bernoulli along a streamline through the disc:  Δp = (1 - u_w²)/2
* `hM`  axial momentum of the stream tube:              Δp = u_d (1 - u_w)
* `hC`  mass in the stream tube (disc radius 1):        u_d = u_w r_w²

Here `u_d` is the mean axial velocity through the disc, `u_w` the velocity and `r_w` the
radius of the far wake.  Existence of the flow is NOT proved here.
-/
import Mathlib

namespace BADE

/-- Froude's theorem: the velocity at the disc is the mean of free-stream and wake velocity. -/
theorem froude {dp ud uw : ℝ} (huw : uw ≠ 1)
    (hB : dp = (1 - uw ^ 2) / 2) (hM : dp = ud * (1 - uw)) :
    ud = (1 + uw) / 2 := by
  have h1 : (1 - uw) ≠ 0 := sub_ne_zero.mpr (Ne.symm huw)
  have : ud * (1 - uw) = (1 + uw) / 2 * (1 - uw) := by rw [← hM, hB]; ring
  exact mul_right_cancel₀ h1 this

/-- The far wake for a general pressure drop `0 ≤ dp < 1/2`. -/
theorem wake_velocity {dp uw : ℝ} (huw : 0 ≤ uw) (hB : dp = (1 - uw ^ 2) / 2) :
    uw = Real.sqrt (1 - 2 * dp) := by
  have h : 1 - 2 * dp = uw ^ 2 := by rw [hB]; ring
  rw [h, Real.sqrt_sq huw]

/-- **Betz disc, Δp = 4/9.**  Wake velocity 1/3, disc velocity 2/3, wake radius √2. -/
theorem betz_far_wake {ud uw rw : ℝ} (huw : 0 < uw) (hrw : 0 ≤ rw)
    (hB : (4 / 9 : ℝ) = (1 - uw ^ 2) / 2)
    (hM : (4 / 9 : ℝ) = ud * (1 - uw))
    (hC : ud = uw * rw ^ 2) :
    uw = 1 / 3 ∧ ud = 2 / 3 ∧ rw = Real.sqrt 2 := by
  have huw' : uw = 1 / 3 := by
    have h : (uw - 1 / 3) * (uw + 1 / 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h <;> linarith
  have hud : ud = 2 / 3 := by
    rw [huw'] at hM; linarith
  refine ⟨huw', hud, ?_⟩
  have hr2 : rw ^ 2 = 2 := by
    rw [huw', hud] at hC; linarith
  rw [← hr2, Real.sqrt_sq hrw]

/-- In particular the wake radius is finite and larger than the disc radius 1. -/
theorem betz_wake_radius_bounds {ud uw rw : ℝ} (huw : 0 < uw) (hrw : 0 ≤ rw)
    (hB : (4 / 9 : ℝ) = (1 - uw ^ 2) / 2)
    (hM : (4 / 9 : ℝ) = ud * (1 - uw))
    (hC : ud = uw * rw ^ 2) :
    1 < rw ∧ rw < 3 / 2 := by
  obtain ⟨-, -, h⟩ := betz_far_wake huw hrw hB hM hC
  have h2 : rw ^ 2 = 2 := by rw [h]; exact Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- Strength of the far-wake vortex sheet (velocity jump across the wake boundary). -/
theorem betz_far_sheet_strength {ud uw rw : ℝ} (huw : 0 < uw) (hrw : 0 ≤ rw)
    (hB : (4 / 9 : ℝ) = (1 - uw ^ 2) / 2)
    (hM : (4 / 9 : ℝ) = ud * (1 - uw))
    (hC : ud = uw * rw ^ 2) :
    1 - uw = 2 / 3 := by
  obtain ⟨h, -, -⟩ := betz_far_wake huw hrw hB hM hC
  rw [h]; norm_num

end BADE
