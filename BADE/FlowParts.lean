/-
  BADE – first proved parts of the full statement
  ===============================================

  The conjecture `BADE_conjecture` (`Statement.lean`) asks for a flow `F` with
  `IsBetzFlow F` and the four properties BADE 1–4.  This file proves three
  statements that connect the objects of that conjecture (`FlowDefs.lean`) with
  the building blocks already in the project.  No `sorry`.

  A. Bernoulli from Euler (`IsBetzFlow.head_transport`).
     For a Betz flow the total head `H = p + (u² + v²)/2` satisfies
     `u ∂H/∂x + v ∂H/∂r = 0` at every point of the fluid region: `H` is
     transported by the flow.  This is the differential form of hypothesis `hB`
     of `MomentumTheory.lean`, here derived from the Euler equations.

  B. Sheet strength and Bernoulli jump (`gamma_le`, `jump_le_gamma_mul`,
     `gamma_ge_of_jump`).  If the speeds on both sides of the sheet are at most
     `M`, then `γ ≤ 2M`; and if the sheet carries the jump
     `|v⁺|² - |v⁻|² = c > 0`, then `γ ≥ c / (2M)`.  So bounded velocity (BADE 3)
     gives a bounded sheet strength (BADE 1, near the edge), and the strength
     cannot fade out towards the edge.

  C. The Schmidt–Sparenberg velocity has no limit at the edge
     (`ssVel_sheet`, `not_tendsto_ssVel_sheet`).  On the outer side of the
     spiral `q̄ = V u₀ e^{iξ}`, `ξ = ln ρ`: constant speed `V`, direction turning
     without end as `ρ → 0`.  This is the state that `EdgeC1.lean` leaves open:
     bounded velocity, full jump, no one-sided limit.

  Not proved: existence of `F` (BADE 1), that the edge of `F` is in the
  Schmidt–Sparenberg state (BADE 2), and the integral balances `hM`, `hC` of
  `MomentumTheory.lean` (BADE 4).
-/
import Mathlib
import BADE.FlowDefs
import BADE.SchmidtSparenberg

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### A. Bernoulli from Euler -/

/-- **Bernoulli, differential form.**  In the fluid region of a Betz flow the
total head is transported by the flow: `u ∂H/∂x + v ∂H/∂r = 0`.  Follows from
the two Euler equations alone (continuity is not needed). -/
theorem IsBetzFlow.head_transport {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : q ∈ F.region) :
    F.u q * fderiv ℝ F.head q (1, 0) + F.v q * fderiv ℝ F.head q (0, 1) = 0 := by
  have hn : F.region ∈ 𝓝 q := h.region_open.mem_nhds hq
  have hu : HasFDerivAt F.u (fderiv ℝ F.u q) q :=
    ((h.u_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hv : HasFDerivAt F.v (fderiv ℝ F.v q) q :=
    ((h.v_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hp : HasFDerivAt F.p (fderiv ℝ F.p q) q :=
    ((h.p_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hH : HasFDerivAt F.head
      (fderiv ℝ F.p q + (F.u q) • fderiv ℝ F.u q + (F.v q) • fderiv ℝ F.v q) q := by
    have h1 := hp.add (((hu.pow 2).add (hv.pow 2)).const_mul (1 / 2 : ℝ))
    have hfun : F.head = F.p + fun y => (1 / 2 : ℝ) * (((fun x => F.u x ^ 2) + fun x => F.v x ^ 2) y) := by
      funext x
      simp only [Flow.head, Pi.add_apply]
      ring
    rw [hfun]
    refine h1.congr_fderiv ?_
    ext <;> simp <;> ring
  rw [hH.fderiv]
  have ex := h.euler_x q hq
  have er := h.euler_r q hq
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination F.u q * ex + F.v q * er

/-! ### B. Sheet strength and Bernoulli jump -/

/-- A point of the meridional plane as a complex number. -/
def toC (a : ℝ × ℝ) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

theorem eucl_eq_norm (a : ℝ × ℝ) : eucl a = ‖toC a‖ := by
  rw [toC, Complex.norm_add_mul_I, eucl]

theorem toC_sub (a b : ℝ × ℝ) : toC (a - b) = toC a - toC b := by
  simp only [toC, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem eucl_nonneg (a : ℝ × ℝ) : 0 ≤ eucl a := Real.sqrt_nonneg _

/-- Triangle inequality for the sheet strength: `γ ≤ |v⁺| + |v⁻|`. -/
theorem Flow.gamma_le_add (F : Flow) (s : ℝ) :
    F.gamma s ≤ eucl (F.velPlus s) + eucl (F.velMinus s) := by
  rw [Flow.gamma, eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, toC_sub]
  exact norm_sub_le _ _

/-- **Bounded speeds ⇒ bounded strength.** -/
theorem Flow.gamma_le (F : Flow) {s M : ℝ} (hp : eucl (F.velPlus s) ≤ M)
    (hm : eucl (F.velMinus s) ≤ M) : F.gamma s ≤ 2 * M := by
  have := F.gamma_le_add s
  linarith

/-- The Bernoulli jump is at most `γ (|v⁺| + |v⁻|)`. -/
theorem Flow.jump_le_gamma_mul (F : Flow) (s : ℝ) :
    eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2
      ≤ F.gamma s * (eucl (F.velPlus s) + eucl (F.velMinus s)) := by
  have h1 : eucl (F.velPlus s) - eucl (F.velMinus s) ≤ F.gamma s := by
    rw [Flow.gamma, eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, toC_sub]
    exact norm_sub_norm_le _ _
  have h2 : 0 ≤ eucl (F.velPlus s) + eucl (F.velMinus s) :=
    add_nonneg (eucl_nonneg _) (eucl_nonneg _)
  calc eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2
      = (eucl (F.velPlus s) - eucl (F.velMinus s))
          * (eucl (F.velPlus s) + eucl (F.velMinus s)) := by ring
    _ ≤ F.gamma s * (eucl (F.velPlus s) + eucl (F.velMinus s)) :=
        mul_le_mul_of_nonneg_right h1 h2

/-- **The sheet cannot fade out.**  If the sheet carries the jump
`|v⁺|² - |v⁻|² = c` at `s` and both speeds are at most `M`, then
`γ ≥ c / (2M)`. -/
theorem Flow.gamma_ge_of_jump (F : Flow) {s M c : ℝ} (hM : 0 < M)
    (hp : eucl (F.velPlus s) ≤ M) (hm : eucl (F.velMinus s) ≤ M)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = c) :
    c / (2 * M) ≤ F.gamma s := by
  have h1 := F.jump_le_gamma_mul s
  have hg : 0 ≤ F.gamma s := eucl_nonneg _
  have h2 : F.gamma s * (eucl (F.velPlus s) + eucl (F.velMinus s)) ≤ F.gamma s * (2 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hg
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Betz disc, jump `8/9`: with speeds at most `M` on both sides,
`4 / (9 M) ≤ γ ≤ 2 M`. -/
theorem Flow.gamma_bounds_betz (F : Flow) {s M : ℝ} (hM : 0 < M)
    (hp : eucl (F.velPlus s) ≤ M) (hm : eucl (F.velMinus s) ≤ M)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    4 / (9 * M) ≤ F.gamma s ∧ F.gamma s ≤ 2 * M := by
  refine ⟨?_, F.gamma_le hp hm⟩
  have := F.gamma_ge_of_jump hM hp hm hj
  have e : (8 / 9 : ℝ) / (2 * M) = 4 / (9 * M) := by
    field_simp
    ring
  rwa [e] at this

/-! ### C. The Schmidt–Sparenberg velocity has no limit at the edge -/

/-- On the outer side of the spiral the conjugate velocity is `V u₀ e^{iξ}`,
`ξ = ln ρ`. -/
theorem ssVel_sheet (V ξ : ℝ) :
    ssVel V (sheet ξ) = V * u0 * Complex.exp (Complex.I * ξ) := by
  rw [ssVel, ssExp_mul_sheet]

theorem u0_ne_zero : u0 ≠ 0 := by
  intro h
  have := norm_u0
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- **No limit at the edge.**  For `V ≠ 0` the Schmidt–Sparenberg velocity on
the outer side of the sheet has no limit as the edge is approached
(`ξ = ln ρ → -∞`), although its modulus is the constant `|V|`. -/
theorem not_tendsto_ssVel_sheet {V : ℝ} (hV : V ≠ 0) :
    ¬ ∃ w : ℂ, Tendsto (fun ξ : ℝ => ssVel V (sheet ξ)) atBot (𝓝 w) := by
  rintro ⟨w, hw⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- two sequences ξₙ → -∞
  have ha : Tendsto (fun n : ℕ => -((n : ℝ) * (2 * Real.pi))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpi)
  have hb : Tendsto (fun n : ℕ => -((n : ℝ) * (2 * Real.pi)) - Real.pi) atTop atBot :=
    tendsto_atBot_add_const_right _ _ ha
  -- values along them
  have va : ∀ n : ℕ, ssVel V (sheet (-((n : ℝ) * (2 * Real.pi)))) = V * u0 := by
    intro n
    rw [ssVel_sheet]
    have e : Complex.I * ((-((n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)
        = ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have vb : ∀ n : ℕ, ssVel V (sheet (-((n : ℝ) * (2 * Real.pi)) - Real.pi)) = -(V * u0) := by
    intro n
    rw [ssVel_sheet]
    have e : Complex.I * ((-((n : ℝ) * (2 * Real.pi)) - Real.pi : ℝ) : ℂ)
        = ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have la : Tendsto (fun _ : ℕ => (V : ℂ) * u0) atTop (𝓝 w) := by
    have := hw.comp ha
    refine this.congr fun n => ?_
    exact va n
  have lb : Tendsto (fun _ : ℕ => -((V : ℂ) * u0)) atTop (𝓝 w) := by
    have := hw.comp hb
    refine this.congr fun n => ?_
    exact vb n
  have e1 : (V : ℂ) * u0 = w := tendsto_nhds_unique tendsto_const_nhds la
  have e2 : -((V : ℂ) * u0) = w := tendsto_nhds_unique tendsto_const_nhds lb
  have h0 : (V : ℂ) * u0 = 0 := by
    have : (V : ℂ) * u0 = -((V : ℂ) * u0) := e1.trans e2.symm
    linear_combination (1 / 2 : ℂ) * this
  rcases mul_eq_zero.mp h0 with h | h
  · exact hV (by exact_mod_cast h)
  · exact u0_ne_zero h

/-- Summary for the outer side of the spiral: constant speed `V`, and no limit
of the velocity at the edge. -/
theorem ssVel_sheet_bounded_no_limit {V : ℝ} (hV : 0 < V) :
    (∀ ξ : ℝ, ‖ssVel V (sheet ξ)‖ = V) ∧
    ¬ ∃ w : ℂ, Tendsto (fun ξ : ℝ => ssVel V (sheet ξ)) atBot (𝓝 w) :=
  ⟨fun ξ => speed_outer hV.le ξ, not_tendsto_ssVel_sheet hV.ne'⟩

end

end BADE
