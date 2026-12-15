/-
  BADE – the edge state as a backward attractor of the turning rate
  =================================================================

  Write the sheet near the edge as `θ = Θ(ξ)`, `ξ = ln ρ`, with turning rate
  `B = -Θ'`.  The Schmidt–Sparenberg spiral is `B ≡ 1`, and L4
  (`SchmidtSparenbergEdge`) asks for `θ + ln ρ → const` as `ρ → 0⁺`.
  This file proves (no `sorry`):

  * `adRate_one`, `adM_one`, `one_half_lt_adM_one`
       `B = 1` is a fixed point of the first-order formula of `Adiabatic.lean`
       (`κ = 1 + i`, `e^{-2πκ} = e^{-2π}` is real, so `Im h = 0`), and there
       `M = 1/(1 - e^{-2π}) - ½ > ½`, so both one-sided speeds are real.
       (`Im h` also vanishes at `B = 1/√3` and `B = √3`, where `M < ½`; these are
       not admissible.  Not formalised.)
  * `backward_exp_attraction`
       if `(B - B*) B' ≥ μ (B - B*)²` on `(-∞, ξ₀]`, then
       `|B(ξ) - B*| ≤ |B(ξ₀) - B*| e^{μ(ξ - ξ₀)}` there: a fixed point that repels
       outwards (in `ξ`) attracts exponentially towards the edge (`ξ → -∞`).
  * `tendsto_atBot_of_hasDerivAt_exp_bound`
       `|g'| ≤ C e^{μξ}` on `(-∞, ξ₀]` gives a limit of `g` at `-∞`.
  * `spiral_of_exp_rate`
       `|B - 1| ≤ C e^{μξ}` on `(-∞, ξ₀]` gives `Θ(ln ρ) + ln ρ → c` as `ρ → 0⁺`,
       the spiral statement of L4 for the polar angle `Θ`.
  * `spiral_of_backward_attraction`
       the two together: if `(B - 1) B' ≥ μ (B - 1)²` with `μ > 0` on
       `(-∞, ξ₀]`, then `Θ(ln ρ) + ln ρ → c`.

  NOT proved, and the actual content of L4:
    * that the turning rate of the Betz sheet satisfies the attraction inequality
      `(B - 1) B' ≥ μ (B - 1)²` near the edge, or any ODE at all there.  The
      first-order formula is derived for small `B` and slow variation; near
      `B = 1` a perturbation `~ e^{μξ}` with `μ ≈ 1` has `B''` of the same size as
      `B'`, and `B''` is neglected.  Numerically the slope of `adRate` at `B = 1`
      is about `+0.98`, but this number is not reliable for that reason.  The
      correct linearisation is the mode problem of `NeutralModes.lean`, of which
      only the absence of neutral modes is proved;
    * that the sheet stays near `B = 1` all the way into the edge (trapping);
    * the connection of `Θ` with `SchmidtSparenbergEdge F` for a flow `F`.
-/
import Mathlib
import BADE.Adiabatic
import BADE.AdiabaticODE

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### A. `B = 1` is a fixed point of the first-order formula -/

theorem adR_one : adR 1 = 2 * Real.pi := by
  unfold adR
  ring

theorem adP_one : adP 1 = 2 * Real.pi := by
  unfold adP
  ring

/-- `Im h(κ(1)) = 0`. -/
theorem adH_kappa_one_im : (adH (adKappa 1)).im = 0 := by
  rw [adH_kappa_im, adR_one, Real.sin_two_pi]
  simp

/-- **`B = 1` is a fixed point** of the first-order formula: `adRate 1 = 0`. -/
theorem adRate_one : adRate 1 = 0 := by
  simp [adRate, adH_kappa_one_im]

/-- At the fixed point, `M = 1/(1 - e^{-2π}) - ½`. -/
theorem adM_one : adM 1 = 1 / (1 - Real.exp (-(2 * Real.pi))) - 1 / 2 := by
  have he : Real.exp (-(2 * Real.pi)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at this
  have hne : (1 - Real.exp (-(2 * Real.pi))) ≠ 0 := by linarith
  rw [adM, adRate_one, zero_mul, add_zero, adH_kappa_re, adP_one, adR_one,
    Real.cos_two_pi, Real.sin_two_pi]
  field_simp
  ring

/-- At the fixed point `M > ½`, so `V_in² = λ²(M - ½) > 0`. -/
theorem one_half_lt_adM_one : 1 / 2 < adM 1 := by
  rw [adM_one]
  have he0 : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
  have he : Real.exp (-(2 * Real.pi)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at this
  have h1 : 1 < 1 / (1 - Real.exp (-(2 * Real.pi))) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  linarith

/-! ### B. Exponential attraction towards the edge -/

/-- **Backward exponential attraction.**  If `(B - B*) B' ≥ μ (B - B*)²` on
`(-∞, ξ₀]`, then `|B(ξ) - B*| ≤ |B(ξ₀) - B*| e^{μ(ξ - ξ₀)}` for `ξ ≤ ξ₀`. -/
theorem backward_exp_attraction {B B' : ℝ → ℝ} {Bs μ ξ₀ : ℝ}
    (hB : ∀ ξ ∈ Iic ξ₀, HasDerivAt B (B' ξ) ξ)
    (hμ : ∀ ξ ∈ Iic ξ₀, μ * (B ξ - Bs) ^ 2 ≤ (B ξ - Bs) * B' ξ) :
    ∀ ξ ∈ Iic ξ₀, |B ξ - Bs| ≤ |B ξ₀ - Bs| * Real.exp (μ * (ξ - ξ₀)) := by
  have hW : MonotoneOn
      (fun ξ => (B ξ - Bs) * (B ξ - Bs) * Real.exp (-2 * μ * ξ)) (Iic ξ₀) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Iic ξ₀)
      (g' := fun ξ => (B' ξ * (B ξ - Bs) + (B ξ - Bs) * B' ξ) * Real.exp (-2 * μ * ξ)
        + (B ξ - Bs) * (B ξ - Bs) * (Real.exp (-2 * μ * ξ) * (-2 * μ)))
      (fun ξ hξ => by
        have h1 := (hB ξ hξ).sub_const Bs
        have h2 := ((hasDerivAt_id' ξ).const_mul (-2 * μ)).exp
        have h3 := (h1.mul h1).mul h2
        exact h3.congr_deriv (by simp only [Pi.mul_apply]; ring))
      (fun ξ hξ => by
        have := mul_nonneg (sub_nonneg.2 (hμ ξ hξ)) (Real.exp_pos (-2 * μ * ξ)).le
        show 0 ≤ (B' ξ * (B ξ - Bs) + (B ξ - Bs) * B' ξ) * Real.exp (-2 * μ * ξ)
          + (B ξ - Bs) * (B ξ - Bs) * (Real.exp (-2 * μ * ξ) * (-2 * μ))
        nlinarith [this])
  intro ξ hξ
  have hle : (B ξ - Bs) * (B ξ - Bs) * Real.exp (-2 * μ * ξ)
      ≤ (B ξ₀ - Bs) * (B ξ₀ - Bs) * Real.exp (-2 * μ * ξ₀) :=
    hW hξ (Set.mem_Iic.2 le_rfl) hξ
  have e1 : Real.exp (2 * μ * (ξ - ξ₀))
      = Real.exp (-2 * μ * ξ₀) / Real.exp (-2 * μ * ξ) := by
    rw [← Real.exp_sub]
    ring_nf
  have key : (B ξ - Bs) ^ 2 ≤ (B ξ₀ - Bs) ^ 2 * Real.exp (2 * μ * (ξ - ξ₀)) := by
    rw [e1, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    nlinarith [hle]
  have hr : (|B ξ₀ - Bs| * Real.exp (μ * (ξ - ξ₀))) ^ 2
      = (B ξ₀ - Bs) ^ 2 * Real.exp (2 * μ * (ξ - ξ₀)) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have := Real.sqrt_le_sqrt (key.trans_eq hr.symm)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this

/-- **A limit at `-∞`** from an exponentially small derivative. -/
theorem tendsto_atBot_of_hasDerivAt_exp_bound {g g' : ℝ → ℝ} {C μ ξ₀ : ℝ} (hμ : 0 < μ)
    (hg : ∀ ξ ∈ Iic ξ₀, HasDerivAt g (g' ξ) ξ)
    (hb : ∀ ξ ∈ Iic ξ₀, |g' ξ| ≤ C * Real.exp (μ * ξ)) :
    ∃ c, Tendsto g atBot (𝓝 c) := by
  have hC : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos (μ * ξ₀))).1
      ((abs_nonneg _).trans (hb ξ₀ (Set.mem_Iic.2 le_rfl)))
  have hE : ∀ ξ, HasDerivAt (fun x => C / μ * Real.exp (μ * x))
      (C * Real.exp (μ * ξ)) ξ := fun ξ => by
    have := (((hasDerivAt_id' ξ).const_mul μ).exp).const_mul (C / μ)
    exact this.congr_deriv (by field_simp)
  have hp : MonotoneOn (fun x => g x + C / μ * Real.exp (μ * x)) (Iic ξ₀) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Iic ξ₀)
      (g' := fun x => g' x + C * Real.exp (μ * x))
      (fun x hx => (hg x hx).add (hE x))
      (fun x hx => by
        have := (abs_le.1 (hb x hx)).1
        show 0 ≤ g' x + C * Real.exp (μ * x)
        linarith)
  have hq : AntitoneOn (fun x => g x - C / μ * Real.exp (μ * x)) (Iic ξ₀) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Iic ξ₀)
      (g' := fun x => g' x - C * Real.exp (μ * x))
      (fun x hx => (hg x hx).sub (hE x))
      (fun x hx => by
        have := (abs_le.1 (hb x hx)).2
        show g' x - C * Real.exp (μ * x) ≤ 0
        linarith)
  set P : ℝ → ℝ := fun x => g (min x ξ₀) + C / μ * Real.exp (μ * min x ξ₀) with hP
  have hPmono : Monotone P := fun x y hxy =>
    hp (min_le_right x ξ₀) (min_le_right y ξ₀) (min_le_min_right ξ₀ hxy)
  have hPbdd : BddBelow (range P) := by
    refine ⟨g ξ₀ - C / μ * Real.exp (μ * ξ₀), ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hq (min_le_right x ξ₀) (Set.mem_Iic.2 le_rfl) (min_le_right x ξ₀)
    have h2 : 0 ≤ C / μ * Real.exp (μ * min x ξ₀) :=
      mul_nonneg (div_nonneg hC hμ.le) (Real.exp_pos _).le
    simp only [hP]
    simp only at h1
    linarith
  have hPlim := tendsto_atBot_ciInf hPmono hPbdd
  have hexp : Tendsto (fun x => C / μ * Real.exp (μ * x)) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hμ)
    simpa using h.const_mul (C / μ)
  refine ⟨(⨅ i, P i) - 0, ?_⟩
  have hev : (fun x => P x - C / μ * Real.exp (μ * x)) =ᶠ[atBot] g := by
    filter_upwards [eventually_le_atBot ξ₀] with x hx
    simp only [hP, min_eq_left hx]
    ring
  exact (hPlim.sub hexp).congr' hev

/-- **Spiral from an exponential rate.**  If the turning rate `B = -Θ'` satisfies
`|B - 1| ≤ C e^{μξ}` on `(-∞, ξ₀]`, `μ > 0`, then `Θ(ln ρ) + ln ρ` has a limit as
`ρ → 0⁺`: the sheet is asymptotically the Schmidt–Sparenberg spiral (the
statement of L4 for the polar angle `Θ`). -/
theorem spiral_of_exp_rate {Θ : ℝ → ℝ} {C μ ξ₀ : ℝ} (hμ : 0 < μ)
    (hΘ : ∀ ξ ∈ Iic ξ₀, HasDerivAt Θ (deriv Θ ξ) ξ)
    (hrate : ∀ ξ ∈ Iic ξ₀, |-deriv Θ ξ - 1| ≤ C * Real.exp (μ * ξ)) :
    ∃ c, Tendsto (fun ρ => Θ (Real.log ρ) + Real.log ρ) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c, hc⟩ := tendsto_atBot_of_hasDerivAt_exp_bound (g := fun ξ => Θ ξ + ξ)
    (g' := fun ξ => deriv Θ ξ + 1) hμ
    (fun ξ hξ => (hΘ ξ hξ).add (hasDerivAt_id' ξ))
    (fun ξ hξ => by
      have e : deriv Θ ξ + 1 = -(-deriv Θ ξ - 1) := by ring
      rw [e, abs_neg]
      exact hrate ξ hξ)
  exact ⟨c, hc.comp Real.tendsto_log_nhdsGT_zero⟩

/-- **Spiral from backward attraction.**  If the turning rate `B = -Θ'` satisfies
`(B - 1) B' ≥ μ (B - 1)²` with `μ > 0` on `(-∞, ξ₀]`, then `Θ(ln ρ) + ln ρ` has a
limit as `ρ → 0⁺`.  The hypothesis is NOT proved for the Betz sheet. -/
theorem spiral_of_backward_attraction {Θ : ℝ → ℝ} {μ ξ₀ : ℝ} (hμ : 0 < μ)
    (hΘ : ∀ ξ ∈ Iic ξ₀, HasDerivAt Θ (deriv Θ ξ) ξ)
    (hB : ∀ ξ ∈ Iic ξ₀,
      HasDerivAt (fun η => -deriv Θ η) (deriv (fun η => -deriv Θ η) ξ) ξ)
    (hatt : ∀ ξ ∈ Iic ξ₀, μ * (-deriv Θ ξ - 1) ^ 2
      ≤ (-deriv Θ ξ - 1) * deriv (fun η => -deriv Θ η) ξ) :
    ∃ c, Tendsto (fun ρ => Θ (Real.log ρ) + Real.log ρ) (𝓝[>] 0) (𝓝 c) := by
  have h := backward_exp_attraction (B := fun η => -deriv Θ η)
    (B' := deriv (fun η => -deriv Θ η)) (Bs := 1) hB hatt
  refine spiral_of_exp_rate (C := |-deriv Θ ξ₀ - 1| * Real.exp (-(μ * ξ₀))) hμ hΘ ?_
  intro ξ hξ
  have e : Real.exp (μ * (ξ - ξ₀)) = Real.exp (-(μ * ξ₀)) * Real.exp (μ * ξ) := by
    rw [← Real.exp_add]
    ring_nf
  have := h ξ hξ
  rw [e] at this
  linarith

end

end BADE
