/-
  BADE – the adiabatic law of the slowly turning spiral
  =====================================================

  Outside the edge state the sheet is a spiral `θ_s = -∫ B d ln ρ` whose turning
  rate `B` varies slowly with `ξ = ln ρ`.  The note `BetzVortexSheet`
  (Sect. "The slowly turning spiral: the adiabatic law") gives

      dB/d ln ρ = -2 B³ [1 + O(B²)],      M = ½ coth(2πB) [1 + O(B²)],        (*)

  where `V_out² = λ² (M + ½)`, `V_in² = λ² (M - ½)`, `λ² = -2b`.

  This file proves what can be proved about (*).  No `sorry`.

  A. Consequences and consistency of the law.
     * `adiabatic_integral`, `adiabatic_solution`
          `B' = -2B³` on an interval gives `1/B² = 4 (ξ - ξ_s)`, i.e.
          `B = [4 ln(ρ/ρ_s)]^{-1/2}`.
     * `coth_law_product`
          `M = ½ coth x` with `x = 2πB` is the relation
          `V_out V_in sinh(2πB) = -b`.
     * `tanhRate_leading`
          the tanh law `B' = -(B²/π) tanh(2πB)` has the leading term `-2B³`.

  B. The first-order formula.  With `a = 1 - iB`, `κ = 2B/a`,
     `h(κ) = 1/(1 - e^{-2πκ})`, the bracket of the note is `h + B' K`,
        `K = (κ/2 - i) h''/a² + (1/(a ā) + 1/a²) h'`.
     Tangency is `Im (h + B' K) = 0`, i.e. `B' = -Im h / Im K` (`adRate`), and
     `M + ½ = Re (h + B' K)` (`adM`).
     * `hasDerivAt_adH`, `hasDerivAt_adH'`
          `adH'`, `adH''` are the derivatives of `h`.
     * `adiabatic_first_order`
          `adRate B / B³ → -2` as `B → 0⁺`.
     * `adiabatic_first_order_M`
          `adM B / (½ coth(2πB)) → 1` as `B → 0⁺`.
     These are the two statements (*) in the form of limits.

  The derivation of the first-order formula from the Plemelj representation, to first
  order in B' for the quadratic expansion of the sheet, is in `AdiabaticPlemelj.lean`.

  NOT proved, and not formalised here:
    * that the terms neglected in the first-order formula are small
      (a multiple-scale expansion without an error bound);
    * that the vortex sheet of the Betz flow, or of the plane inner problem,
      follows the law.  These are stated as conjectures in
      `AdiabaticStatement.lean`.
-/
import Mathlib

open Filter Topology Set Complex

namespace BADE

noncomputable section

/-! ### A. Consequences and consistency of the law -/

/-- **Integral of the adiabatic law.**  If `B' = -2B³` on an interval of
`ξ = ln ρ` and `B > 0` there, then `1/B²` grows linearly with slope 4. -/
theorem adiabatic_integral {B : ℝ → ℝ} {a b : ℝ}
    (hB : ∀ ξ ∈ Ioo a b, HasDerivAt B (-2 * B ξ ^ 3) ξ) (hpos : ∀ ξ ∈ Ioo a b, 0 < B ξ)
    {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ∈ Ioo a b) (h₂ : ξ₂ ∈ Ioo a b) :
    1 / B ξ₂ ^ 2 - 1 / B ξ₁ ^ 2 = 4 * (ξ₂ - ξ₁) := by
  have hg : ∀ ξ ∈ Ioo a b, HasDerivAt (fun ξ => (B ξ ^ 2)⁻¹ - 4 * ξ) 0 ξ := by
    intro ξ hξ
    have hne : B ξ ≠ 0 := (hpos ξ hξ).ne'
    have h1 := ((hB ξ hξ).pow 2).inv (pow_ne_zero 2 hne)
    have h2 : HasDerivAt (fun ξ => (B ξ ^ 2)⁻¹ - 4 * ξ) _ ξ :=
      h1.sub ((hasDerivAt_id ξ).const_mul (4 : ℝ))
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    norm_num
    ring
  have hd : DifferentiableOn ℝ (fun ξ => (B ξ ^ 2)⁻¹ - 4 * ξ) (Ioo a b) := fun ξ hξ =>
    (hg ξ hξ).differentiableAt.differentiableWithinAt
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd
    (fun ξ hξ => (hg ξ hξ).deriv) h₂ h₁
  rw [one_div, one_div]
  linarith

/-- **Solution of the adiabatic law**: `B = [1/B₁² + 4 (ξ - ξ₁)]^{-1/2}`, which is
`[4 ln(ρ/ρ_s)]^{-1/2}` with `ln ρ_s = ξ₁ - 1/(4B₁²)`. -/
theorem adiabatic_solution {B : ℝ → ℝ} {a b : ℝ}
    (hB : ∀ ξ ∈ Ioo a b, HasDerivAt B (-2 * B ξ ^ 3) ξ) (hpos : ∀ ξ ∈ Ioo a b, 0 < B ξ)
    {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ∈ Ioo a b) (h₂ : ξ₂ ∈ Ioo a b) :
    B ξ₂ = 1 / Real.sqrt (1 / B ξ₁ ^ 2 + 4 * (ξ₂ - ξ₁)) := by
  have h := adiabatic_integral hB hpos h₁ h₂
  have hp := hpos ξ₂ h₂
  have e : 1 / B ξ₁ ^ 2 + 4 * (ξ₂ - ξ₁) = (1 / B ξ₂) ^ 2 := by
    rw [one_div_pow]
    linarith
  rw [e, Real.sqrt_sq (by positivity), one_div_one_div]

/-- **The coth law is the product relation.**  With `x = 2πB`: if
`M = ½ coth x`, `V_out² = λ² (M + ½)`, `V_in² = λ² (M - ½)` and `λ² = -2b`, then
`V_out V_in sinh x = -b`. -/
theorem coth_law_product {b lam2 M x Vout Vin : ℝ} (hx : 0 < x) (hb : lam2 = -2 * b)
    (hlam : 0 ≤ lam2) (hM : M = Real.cosh x / (2 * Real.sinh x))
    (hout : Vout ^ 2 = lam2 * (M + 1 / 2)) (hin : Vin ^ 2 = lam2 * (M - 1 / 2))
    (hVo : 0 ≤ Vout) (hVi : 0 ≤ Vin) :
    Vout * Vin * Real.sinh x = -b := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hc := Real.cosh_sq x
  have hMs : M * Real.sinh x = Real.cosh x / 2 := by
    rw [hM]
    field_simp
  have hsq : (Vout * Vin * Real.sinh x) ^ 2 = (-b) ^ 2 := by
    have e : (Vout * Vin * Real.sinh x) ^ 2
        = lam2 ^ 2 * ((M * Real.sinh x) ^ 2 - Real.sinh x ^ 2 / 4) := by
      have : (Vout * Vin * Real.sinh x) ^ 2 = Vout ^ 2 * Vin ^ 2 * Real.sinh x ^ 2 := by ring
      rw [this, hout, hin]
      ring
    rw [e, hMs, hb]
    linear_combination b ^ 2 * hc
  have h1 : 0 ≤ Vout * Vin * Real.sinh x := by positivity
  have h2 : 0 ≤ -b := by linarith
  have h3 : |Vout * Vin * Real.sinh x| = |-b| := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rwa [abs_of_nonneg h1, abs_of_nonneg h2] at h3

/-- `sinh t / t → 1`. -/
theorem tendsto_sinh_div : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at h
  refine h.congr fun t => ?_
  rw [div_eq_inv_mul]

/-- `sin t / t → 1`. -/
theorem tendsto_sin_div : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h
  refine h.congr fun t => ?_
  rw [div_eq_inv_mul]

/-- `(1 - cos t) / t → 0`. -/
theorem tendsto_one_sub_cos_div :
    Tendsto (fun t : ℝ => (1 - Real.cos t) / t) (𝓝[≠] 0) (𝓝 0) := by
  have h := (Real.hasDerivAt_cos 0).tendsto_slope_zero
  simp only [zero_add, Real.cos_zero, Real.sin_zero, neg_zero, smul_eq_mul] at h
  have h2 := h.neg
  rw [neg_zero] at h2
  refine h2.congr fun t => ?_
  rw [div_eq_inv_mul]
  ring

/-- `(1 - e^{-t}) / t → 1`. -/
theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    simpa using this
  have h := hd.tendsto_slope_zero
  simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
  refine h.congr fun t => ?_
  rw [div_eq_inv_mul]

/-- A positive multiple of `B → 0⁺` tends to `0` through nonzero values. -/
theorem tendsto_pos_ne {f : ℝ → ℝ} (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hpos : ∀ B, 0 < B → 0 < f B) : Tendsto f (𝓝[>] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h0, eventually_nhdsWithin_of_forall fun B hB => (hpos B hB).ne'⟩

/-- The tanh law: `dB/d ln ρ = -(B²/π) tanh(2πB)`. -/
def tanhRate (B : ℝ) : ℝ := -(B ^ 2 / Real.pi) * Real.tanh (2 * Real.pi * B)

/-- **The tanh law has the leading term `-2B³`.** -/
theorem tanhRate_leading : Tendsto (fun B => tanhRate B / B ^ 3) (𝓝[>] 0) (𝓝 (-2)) := by
  have hlin : Tendsto (fun B : ℝ => 2 * Real.pi * B) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun B : ℝ => 2 * Real.pi * B) (𝓝 0) (𝓝 (2 * Real.pi * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hne := tendsto_pos_ne hlin fun B hB => by positivity
  have h1 : Tendsto (fun B : ℝ => Real.sinh (2 * Real.pi * B) / (2 * Real.pi * B)) (𝓝[>] 0)
      (𝓝 1) := tendsto_sinh_div.comp hne
  have h2 : Tendsto (fun B : ℝ => Real.cosh (2 * Real.pi * B)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).comp hlin
    rw [Real.cosh_zero] at this
    exact this
  have h3 : Tendsto (fun B : ℝ => -2 * (Real.sinh (2 * Real.pi * B) / (2 * Real.pi * B)
      / Real.cosh (2 * Real.pi * B))) (𝓝[>] 0) (𝓝 (-2)) := by
    have := (h1.div h2 one_ne_zero).const_mul (-2 : ℝ)
    rw [div_one, mul_one] at this
    exact this
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  have hch : Real.cosh (2 * Real.pi * B) ≠ 0 := (Real.cosh_pos _).ne'
  simp only [tanhRate, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-! ### B. The first-order formula -/

/-- `a = 1 - iB`. -/
def adA (B : ℝ) : ℂ := 1 - (B : ℂ) * I

/-- `κ = 2B / (1 - iB)`. -/
def adKappa (B : ℝ) : ℂ := 2 * (B : ℂ) / adA B

/-- `e^{-2πκ}`. -/
def adE (k : ℂ) : ℂ := cexp (-(2 * (Real.pi : ℂ) * k))

/-- `h(κ) = 1 / (1 - e^{-2πκ})`. -/
def adH (k : ℂ) : ℂ := (1 - adE k)⁻¹

/-- `h'(κ)`. -/
def adH' (k : ℂ) : ℂ := -(2 * (Real.pi : ℂ)) * adE k / (1 - adE k) ^ 2

/-- `h''(κ)`. -/
def adH'' (k : ℂ) : ℂ := (2 * (Real.pi : ℂ)) ^ 2 * adE k * (1 + adE k) / (1 - adE k) ^ 3

theorem hasDerivAt_adE (k : ℂ) : HasDerivAt adE (-(2 * (Real.pi : ℂ)) * adE k) k := by
  have h : HasDerivAt adE _ k := (((hasDerivAt_id k).const_mul (2 * (Real.pi : ℂ))).neg).cexp
  refine h.congr_deriv ?_
  simp only [adE, id, Pi.neg_apply]
  ring

/-- `adH'` is the derivative of `h`. -/
theorem hasDerivAt_adH {k : ℂ} (hk : 1 - adE k ≠ 0) : HasDerivAt adH (adH' k) k := by
  have h : HasDerivAt adH _ k := ((hasDerivAt_adE k).const_sub 1).inv hk
  refine h.congr_deriv ?_
  simp only [adH']
  field_simp

/-- `adH''` is the derivative of `adH'`. -/
theorem hasDerivAt_adH' {k : ℂ} (hk : 1 - adE k ≠ 0) : HasDerivAt adH' (adH'' k) k := by
  have hE := hasDerivAt_adE k
  have hN : HasDerivAt (fun k => -(2 * (Real.pi : ℂ)) * adE k) _ k := hE.const_mul _
  have hD : HasDerivAt (fun k => (1 - adE k) ^ 2) _ k := (hE.const_sub 1).pow 2
  have h : HasDerivAt adH' _ k := hN.div hD (pow_ne_zero 2 hk)
  refine h.congr_deriv ?_
  simp only [adH'']
  field_simp
  norm_num
  ring

/-- The coefficient of `B'` in the bracket:
`K = (κ/2 - i) h''/a² + (1/(a ā) + 1/a²) h'`. -/
def adK (B : ℝ) : ℂ :=
  (adKappa B / 2 - I) * adH'' (adKappa B) / adA B ^ 2
    + (1 / (adA B * (starRingEnd ℂ) (adA B)) + 1 / adA B ^ 2) * adH' (adKappa B)

/-- The turning-rate derivative `B' = dB/d ln ρ` given by tangency,
`Im (h + B' K) = 0`. -/
def adRate (B : ℝ) : ℝ := -(adH (adKappa B)).im / (adK B).im

/-- `M` from `M + ½ = Re (h + B' K)`. -/
def adM (B : ℝ) : ℝ := (adH (adKappa B)).re + adRate B * (adK B).re - 1 / 2

theorem adA_ne_zero (B : ℝ) : adA B ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [adA] at this

theorem adKappa_ne_zero {B : ℝ} (hB : 0 < B) : adKappa B ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hB.ne')) (adA_ne_zero B)

/-- `κ` in real and imaginary part. -/
theorem adKappa_eq (B : ℝ) :
    adKappa B = ((2 * B / (1 + B ^ 2) : ℝ) : ℂ) + ((2 * B ^ 2 / (1 + B ^ 2) : ℝ) : ℂ) * I := by
  have hne : (1 + (B : ℂ) ^ 2) ≠ 0 := by
    have : (1 + B ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [adKappa, div_eq_iff (adA_ne_zero B), adA]
  push_cast
  field_simp
  linear_combination ((B : ℂ) ^ 3) * I_sq

/-- The algebraic identity behind the limit of `K B³`: with `d = 1 - e^{-2πκ}`,
`u = d/(2πκ)` and `B = κ a / 2`. -/
theorem adK_algebra {k a ac e d Bc : ℂ} (hk : k ≠ 0) (ha : a ≠ 0) (hac : ac ≠ 0) (hd : d ≠ 0)
    (hB : Bc = k * a / 2) :
    ((k / 2 - I) * ((2 * (Real.pi : ℂ)) ^ 2 * e * (1 + e) / d ^ 3) / a ^ 2
        + (1 / (a * ac) + 1 / a ^ 2) * (-(2 * (Real.pi : ℂ)) * e / d ^ 2)) * Bc ^ 3
      = ((k / 2 - I) * (e * (1 + e) / (2 * (Real.pi : ℂ) * (d / (2 * (Real.pi : ℂ) * k)) ^ 3)) / a ^ 2
          + (1 / (a * ac) + 1 / a ^ 2)
            * (-e / (2 * (Real.pi : ℂ) * (d / (2 * (Real.pi : ℂ) * k)) ^ 2)) * k) * a ^ 3 / 8 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  subst hB
  field_simp
  ring

/-! #### `h(κ)` in real form -/

/-- `p = Re 2πκ`. -/
def adP (B : ℝ) : ℝ := 4 * Real.pi * B / (1 + B ^ 2)

/-- `r = Im 2πκ`. -/
def adR (B : ℝ) : ℝ := 4 * Real.pi * B ^ 2 / (1 + B ^ 2)

theorem adE_kappa (B : ℝ) :
    (adE (adKappa B)).re = Real.exp (-adP B) * Real.cos (adR B) ∧
    (adE (adKappa B)).im = -(Real.exp (-adP B) * Real.sin (adR B)) := by
  have h : -(2 * (Real.pi : ℂ) * adKappa B) = ((-adP B : ℝ) : ℂ) + ((-adR B : ℝ) : ℂ) * I := by
    rw [adKappa_eq, adP, adR]
    push_cast
    ring
  rw [adE, h]
  constructor
  · rw [Complex.exp_re]
    simp
  · rw [Complex.exp_im]
    simp

theorem adH_kappa_im (B : ℝ) :
    (adH (adKappa B)).im = -(Real.exp (-adP B) * Real.sin (adR B)) /
      ((1 - Real.exp (-adP B) * Real.cos (adR B)) ^ 2
        + (Real.exp (-adP B) * Real.sin (adR B)) ^ 2) := by
  obtain ⟨hre, him⟩ := adE_kappa B
  rw [adH, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
  ring

theorem adH_kappa_re (B : ℝ) :
    (adH (adKappa B)).re = (1 - Real.exp (-adP B) * Real.cos (adR B)) /
      ((1 - Real.exp (-adP B) * Real.cos (adR B)) ^ 2
        + (Real.exp (-adP B) * Real.sin (adR B)) ^ 2) := by
  obtain ⟨hre, him⟩ := adE_kappa B
  rw [adH, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
  ring

/-! #### Limits for `B → 0⁺` -/

theorem tendsto_id0 : Tendsto (fun B : ℝ => B) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem tendsto_inv_one_add_sq : Tendsto (fun B : ℝ => 1 / (1 + B ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun B : ℝ => 1 / (1 + B ^ 2)) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
  have h := hc.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem adP_pos {B : ℝ} (hB : 0 < B) : 0 < adP B := by
  unfold adP
  positivity

theorem adR_pos {B : ℝ} (hB : 0 < B) : 0 < adR B := by
  unfold adR
  positivity

theorem tendsto_adP : Tendsto adP (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_id0.const_mul (4 * Real.pi)).mul tendsto_inv_one_add_sq)
  rw [mul_zero, zero_mul] at h
  refine h.congr fun B => ?_
  rw [adP, mul_one_div]

theorem tendsto_adR : Tendsto adR (𝓝[>] 0) (𝓝 0) := by
  have h := (((tendsto_id0.pow 2).const_mul (4 * Real.pi)).mul tendsto_inv_one_add_sq)
  rw [zero_pow two_ne_zero, mul_zero, zero_mul] at h
  refine h.congr fun B => ?_
  rw [adR, mul_one_div]

theorem tendsto_adP_div : Tendsto (fun B => adP B / B) (𝓝[>] 0) (𝓝 (4 * Real.pi)) := by
  have h := tendsto_inv_one_add_sq.const_mul (4 * Real.pi)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  rw [adP]
  field_simp

theorem tendsto_adR_div_sq : Tendsto (fun B => adR B / B ^ 2) (𝓝[>] 0) (𝓝 (4 * Real.pi)) := by
  have h := tendsto_inv_one_add_sq.const_mul (4 * Real.pi)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  rw [adR]
  field_simp

theorem tendsto_adR_div : Tendsto (fun B => adR B / B) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_id0.const_mul (4 * Real.pi)).mul tendsto_inv_one_add_sq
  rw [mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  rw [adR]
  field_simp

/-- `(1 - e^{-p} cos r)/B → 4π`, `e^{-p} sin r / B → 0`, `e^{-p} sin r / B² → 4π`. -/
theorem tendsto_adQ :
    Tendsto (fun B => (1 - Real.exp (-adP B) * Real.cos (adR B)) / B) (𝓝[>] 0) (𝓝 (4 * Real.pi)) ∧
    Tendsto (fun B => Real.exp (-adP B) * Real.sin (adR B) / B) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun B => Real.exp (-adP B) * Real.sin (adR B) / B ^ 2) (𝓝[>] 0)
      (𝓝 (4 * Real.pi)) := by
  have hpne := tendsto_pos_ne tendsto_adP fun B hB => adP_pos hB
  have hrne := tendsto_pos_ne tendsto_adR fun B hB => adR_pos hB
  have e1 : Tendsto (fun B => (1 - Real.exp (-adP B)) / adP B) (𝓝[>] 0) (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.comp hpne
  have e2 : Tendsto (fun B => Real.sin (adR B) / adR B) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sin_div.comp hrne
  have e3 : Tendsto (fun B => (1 - Real.cos (adR B)) / adR B) (𝓝[>] 0) (𝓝 0) :=
    tendsto_one_sub_cos_div.comp hrne
  have ex : Tendsto (fun B => Real.exp (-adP B)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := tendsto_adP.neg
    rw [neg_zero] at h0
    have := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have h := (e1.mul tendsto_adP_div).add ((ex.mul e3).mul tendsto_adR_div)
    simp only [one_mul, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
    have hp := (adP_pos hB).ne'
    have hr := (adR_pos hB).ne'
    field_simp
    ring
  · have h := (ex.mul e2).mul tendsto_adR_div
    simp only [one_mul, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
    have hr := (adR_pos hB).ne'
    field_simp
  · have h := (ex.mul e2).mul tendsto_adR_div_sq
    simp only [one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
    have hr := (adR_pos hB).ne'
    field_simp

theorem adQ_aux_im (x y z : ℝ) {B : ℝ} (hB : B ≠ 0) :
    -(x / B ^ 2) / ((y / B) ^ 2 + (z / B) ^ 2) = -x / (y ^ 2 + z ^ 2) := by
  by_cases hD : y ^ 2 + z ^ 2 = 0
  · have : (y / B) ^ 2 + (z / B) ^ 2 = 0 := by rw [div_pow, div_pow, ← add_div, hD, zero_div]
    rw [this, hD, div_zero, div_zero]
  · field_simp

theorem adQ_aux_re (y z : ℝ) {B : ℝ} (hB : B ≠ 0) :
    y / B / ((y / B) ^ 2 + (z / B) ^ 2) = y / (y ^ 2 + z ^ 2) * B := by
  by_cases hD : y ^ 2 + z ^ 2 = 0
  · have : (y / B) ^ 2 + (z / B) ^ 2 = 0 := by rw [div_pow, div_pow, ← add_div, hD, zero_div]
    rw [this, hD, div_zero, div_zero, zero_mul]
  · field_simp

/-- `Im h(κ) → -1/(4π)`. -/
theorem tendsto_adH_im :
    Tendsto (fun B => (adH (adKappa B)).im) (𝓝[>] 0) (𝓝 (-(1 / (4 * Real.pi)))) := by
  obtain ⟨q1, q2, q3⟩ := tendsto_adQ
  have hne : (4 * Real.pi) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have h := q3.neg.div ((q1.pow 2).add (q2.pow 2)) hne
  have hval : -(4 * Real.pi) / ((4 * Real.pi) ^ 2 + (0 : ℝ) ^ 2) = -(1 / (4 * Real.pi)) := by
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  simp only [Pi.div_apply]
  rw [adH_kappa_im, adQ_aux_im _ _ _ hB0]

/-- `B Re h(κ) → 1/(4π)`. -/
theorem tendsto_adH_re :
    Tendsto (fun B => (adH (adKappa B)).re * B) (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi))) := by
  obtain ⟨q1, q2, -⟩ := tendsto_adQ
  have hne : (4 * Real.pi) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have h := q1.div ((q1.pow 2).add (q2.pow 2)) hne
  have hval : (4 * Real.pi) / ((4 * Real.pi) ^ 2 + (0 : ℝ) ^ 2) = 1 / (4 * Real.pi) := by
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  simp only [Pi.div_apply]
  rw [adH_kappa_re, adQ_aux_re _ _ hB0]

/-! #### The limit of `K B³` -/

theorem tendsto_ofReal0 : Tendsto (fun B : ℝ => (B : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have := continuous_ofReal.tendsto (0 : ℝ)
  rw [ofReal_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_adA : Tendsto adA (𝓝[>] 0) (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝[>] (0 : ℝ))).sub
    (tendsto_ofReal0.mul_const I)
  rw [zero_mul, sub_zero] at this
  exact this

theorem tendsto_adKappa : Tendsto adKappa (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_ofReal0.const_mul (2 : ℂ)).div tendsto_adA one_ne_zero
  rw [mul_zero, zero_div] at this
  exact this

/-- `(1 - e^{-z})/z → 1`. -/
theorem tendsto_cslope : Tendsto (fun z : ℂ => (1 - cexp (-z)) / z) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun z : ℂ => 1 - cexp (-z)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℂ)).cexp).const_sub 1
    simpa using this
  have h := hd.tendsto_slope_zero
  simp only [zero_add, neg_zero, Complex.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
  refine h.congr fun t => ?_
  rw [div_eq_inv_mul]

/-- `u = (1 - e^{-2πκ}) / (2πκ)`. -/
def adU (B : ℝ) : ℂ := (1 - adE (adKappa B)) / (2 * (Real.pi : ℂ) * adKappa B)

theorem pi_ne_zero' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

theorem tendsto_adU : Tendsto adU (𝓝[>] 0) (𝓝 1) := by
  have hw : Tendsto (fun B => 2 * (Real.pi : ℂ) * adKappa B) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := tendsto_adKappa.const_mul (2 * (Real.pi : ℂ))
      rw [mul_zero] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with B hB
      exact mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero') (adKappa_ne_zero hB)
  exact tendsto_cslope.comp hw

theorem tendsto_adE : Tendsto (fun B => adE (adKappa B)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous adE := by
    unfold adE
    fun_prop
  have := (hc.tendsto 0).comp tendsto_adKappa
  have h0 : adE 0 = 1 := by simp [adE]
  rw [h0] at this
  exact this

/-- **`K B³ → -i/(8π)`.** -/
theorem tendsto_adK :
    Tendsto (fun B => adK B * (B : ℂ) ^ 3) (𝓝[>] 0)
      (𝓝 (((-(1 / (8 * Real.pi)) : ℝ) : ℂ) * I)) := by
  have he := tendsto_adE
  have hu := tendsto_adU
  have ha := tendsto_adA
  have hk := tendsto_adKappa
  have hac : Tendsto (fun B => (starRingEnd ℂ) (adA B)) (𝓝[>] 0) (𝓝 1) := by
    have := (Complex.continuous_conj.tendsto 1).comp tendsto_adA
    rw [map_one] at this
    exact this
  have n3 : 2 * (Real.pi : ℂ) * 1 ^ 3 ≠ 0 := by
    simp
  have n2 : 2 * (Real.pi : ℂ) * 1 ^ 2 ≠ 0 := by
    simp
  have T2 := (he.mul (he.const_add 1)).div ((hu.pow 3).const_mul (2 * (Real.pi : ℂ))) n3
  have T1 := he.neg.div ((hu.pow 2).const_mul (2 * (Real.pi : ℂ))) n2
  have P1 := ((((hk.div_const 2).sub_const I).mul T2).div (ha.pow 2) (by norm_num))
  have P2 := ((((tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝[>] (0 : ℝ))).div (ha.mul hac)
    (by norm_num)).add ((tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝[>] (0 : ℝ))).div (ha.pow 2)
    (by norm_num))).mul T1).mul hk
  have tot := ((P1.add P2).mul (ha.pow 3)).div_const 8
  have hval : (((0 : ℂ) / 2 - I) * (1 * (1 + 1) / (2 * (Real.pi : ℂ) * 1 ^ 3)) / 1 ^ 2
      + (1 / (1 * 1) + 1 / 1 ^ 2) * (-1 / (2 * (Real.pi : ℂ) * 1 ^ 2)) * 0) * 1 ^ 3 / 8
      = ((-(1 / (8 * Real.pi)) : ℝ) : ℂ) * I := by
    have := pi_ne_zero'
    push_cast
    field_simp
    ring
  rw [hval] at tot
  refine tot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hu.eventually_ne one_ne_zero] with B hB hU
  have hk0 := adKappa_ne_zero hB
  have ha0 := adA_ne_zero B
  have hac0 : (starRingEnd ℂ) (adA B) ≠ 0 := (map_ne_zero _).mpr ha0
  have hd : 1 - adE (adKappa B) ≠ 0 := by
    intro h0
    apply hU
    rw [adU, h0, zero_div]
  have hBc : (B : ℂ) = adKappa B * adA B / 2 := by
    rw [adKappa]
    field_simp
  exact (adK_algebra hk0 ha0 hac0 hd hBc).symm

theorem adK_im_mul (B : ℝ) : (adK B * (B : ℂ) ^ 3).im = (adK B).im * B ^ 3 := by
  rw [← ofReal_pow, Complex.mul_im, ofReal_re, ofReal_im]
  ring

theorem adK_re_mul (B : ℝ) : (adK B * (B : ℂ) ^ 3).re = (adK B).re * B ^ 3 := by
  rw [← ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im]
  ring

theorem tendsto_adK_im :
    Tendsto (fun B => (adK B).im * B ^ 3) (𝓝[>] 0) (𝓝 (-(1 / (8 * Real.pi)))) := by
  have h := (Complex.continuous_im.tendsto _).comp tendsto_adK
  have hv : ((((-(1 / (8 * Real.pi)) : ℝ) : ℂ)) * I).im = -(1 / (8 * Real.pi)) := by simp
  rw [hv] at h
  exact h.congr fun B => adK_im_mul B

theorem tendsto_adK_re : Tendsto (fun B => (adK B).re * B ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto _).comp tendsto_adK
  have hv : ((((-(1 / (8 * Real.pi)) : ℝ) : ℂ)) * I).re = 0 := by simp
  rw [hv] at h
  exact h.congr fun B => adK_re_mul B

/-! #### The adiabatic law from the first-order formula -/

/-- **Adiabatic law, rate.**  The turning-rate derivative given by the
first-order formula satisfies `B' / B³ → -2` as `B → 0⁺`:
`dB/d ln ρ = -2B³ [1 + o(1)]`. -/
theorem adiabatic_first_order :
    Tendsto (fun B => adRate B / B ^ 3) (𝓝[>] 0) (𝓝 (-2)) := by
  have hne : -(1 / (8 * Real.pi)) ≠ 0 := by
    have := Real.pi_pos
    simp [Real.pi_ne_zero]
  have h := tendsto_adH_im.neg.div tendsto_adK_im hne
  have hval : -(-(1 / (4 * Real.pi))) / -(1 / (8 * Real.pi)) = -2 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [hval] at h
  refine h.congr fun B => ?_
  simp only [Pi.div_apply, adRate]
  rw [div_div]

/-- **Adiabatic law, speeds.**  `M` given by the first-order formula satisfies
`M / (½ coth(2πB)) → 1` as `B → 0⁺`. -/
theorem adiabatic_first_order_M :
    Tendsto (fun B => adM B / (Real.cosh (2 * Real.pi * B) / (2 * Real.sinh (2 * Real.pi * B))))
      (𝓝[>] 0) (𝓝 1) := by
  -- numerator times B
  have hnum : Tendsto (fun B => adM B * B) (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi))) := by
    have h := (tendsto_adH_re.add ((adiabatic_first_order.mul tendsto_adK_re).mul tendsto_id0)).sub
      (tendsto_id0.div_const 2)
    simp only [mul_zero, add_zero, zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
    simp only [adM]
    field_simp
  -- denominator times B
  have hlin : Tendsto (fun B : ℝ => 2 * Real.pi * B) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_id0.const_mul (2 * Real.pi)
    rw [mul_zero] at this
    exact this
  have hne := tendsto_pos_ne hlin fun B hB => by positivity
  have h1 : Tendsto (fun B : ℝ => Real.sinh (2 * Real.pi * B) / (2 * Real.pi * B)) (𝓝[>] 0)
      (𝓝 1) := tendsto_sinh_div.comp hne
  have h2 : Tendsto (fun B : ℝ => Real.cosh (2 * Real.pi * B)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).comp hlin
    rw [Real.cosh_zero] at this
    exact this
  have hden : Tendsto (fun B => Real.cosh (2 * Real.pi * B) / (2 * Real.sinh (2 * Real.pi * B)) * B)
      (𝓝[>] 0) (𝓝 (1 / (4 * Real.pi))) := by
    have h := h2.div (h1.const_mul (4 * Real.pi)) (by simp [Real.pi_ne_zero])
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with B hB
    have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
    have hs : Real.sinh (2 * Real.pi * B) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos (by positivity) (show (0 : ℝ) < B from hB))).ne'
    have := Real.pi_ne_zero
    simp only [Pi.div_apply]
    field_simp
    ring
  have h := hnum.div hden (by simp [Real.pi_ne_zero])
  rw [div_self (by simp [Real.pi_ne_zero])] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB0 : B ≠ 0 := (show (0 : ℝ) < B from hB).ne'
  simp only [Pi.div_apply]
  rw [mul_div_mul_right _ _ hB0]

end

end BADE
