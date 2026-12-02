/-
BADE, building block 2: among the power-law (screw-homogeneous) edge flows the
Schmidt–Sparenberg spiral is the only solution of the local problem.

Candidates.  `q̄ = C ζ^{-a + iβ}` with real `a`, `β`, and a sheet that is a logarithmic
spiral `θ = s · ln ρ`; in the log-coordinate `L = ln ζ` the sheet is the line `L = (1 + i s) ξ`,
its other side `L = (1 + i s) ξ + 2π i`.

Conditions (all along the sheet):
* `hT1`  the velocity is tangent to the sheet on the first side,
* `hT2`  the velocity is tangent to the sheet on the second side,
* `hB`   `|q̄|²(first side) - |q̄|²(second side) = lam2 > 0`.

Conclusion: `a = 1/2`, `β = 1/2`, `s = -1`.  In particular no member with `a = 0` qualifies.
-/
import Mathlib

open Complex

namespace BADE

noncomputable section

/-- Power-law conjugate velocity in the log-coordinate: `q̄ = C ζ^μ = C exp(μ L)`. -/
def plVel (C μ : ℂ) (L : ℂ) : ℂ := C * cexp (μ * L)

/-- A logarithmic spiral `θ = s ln ρ` in log-coordinates. -/
def spiral (s ξ : ℝ) : ℂ := (1 + s * I) * ξ

lemma norm_plVel (C μ L : ℂ) : ‖plVel C μ L‖ = ‖C‖ * Real.exp ((μ * L).re) := by
  rw [plVel, norm_mul, Complex.norm_exp]

/-- A complex number `z` with `Im (z e^{i t ξ}) = 0` for all real `ξ` and `t ≠ 0` vanishes. -/
lemma eq_zero_of_im_rot {z : ℂ} {t : ℝ} (ht : t ≠ 0)
    (h : ∀ ξ : ℝ, (z * cexp ((t * ξ : ℝ) * I)).im = 0) : z = 0 := by
  have h0 := h 0
  have h1 := h (Real.pi / (2 * t))
  have e : t * (Real.pi / (2 * t)) = Real.pi / 2 := by field_simp
  rw [e] at h1
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
  have e2 : cexp ((Real.pi / 2 : ℝ) * I) = I := by
    rw [ofReal_div]; simp
  rw [e2] at h1
  simp only [mul_im, I_re, mul_zero, I_im, mul_one, add_zero] at h1
  exact Complex.ext h1 h0

theorem powerLaw_unique {C : ℂ} {a β s lam2 : ℝ} (hlam : 0 < lam2)
    (hT1 : ∀ ξ : ℝ, (plVel C (-a + β * I) (spiral s ξ)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hT2 : ∀ ξ : ℝ, (plVel C (-a + β * I) (spiral s ξ + 2 * Real.pi * I)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hB : ∀ ξ : ℝ, ‖plVel C (-a + β * I) (spiral s ξ)‖ ^ 2
        - ‖plVel C (-a + β * I) (spiral s ξ + 2 * Real.pi * I)‖ ^ 2 = lam2) :
    a = 1 / 2 ∧ β = 1 / 2 ∧ s = -1 := by
  -- real parts of the exponents on the two sides
  have hre1 : ∀ ξ : ℝ, ((-(a : ℂ) + β * I) * spiral s ξ).re = (-a - β * s) * ξ := by
    intro ξ; simp [spiral]; ring
  have hre2 : ∀ ξ : ℝ, ((-(a : ℂ) + β * I) * (spiral s ξ + 2 * Real.pi * I)).re
      = (-a - β * s) * ξ - 2 * Real.pi * β := by
    intro ξ; simp [spiral]; ring
  set r : ℝ := -a - β * s with hr
  -- Bernoulli at ξ = 0 and ξ = 1
  have B0 := hB 0
  have B1 := hB 1
  rw [norm_plVel, norm_plVel, hre1, hre2] at B0 B1
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one] at B0
  simp only [mul_one] at B1
  set E : ℝ := Real.exp (-(2 * Real.pi * β)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hsplit : Real.exp (r - 2 * Real.pi * β) = Real.exp r * E := by
    rw [hE, ← Real.exp_add]; congr 1
  rw [hsplit] at B1
  have B0' : ‖C‖ ^ 2 * (1 - E ^ 2) = lam2 := by rw [← B0]; ring
  have B1' : Real.exp r ^ 2 * (‖C‖ ^ 2 * (1 - E ^ 2)) = lam2 := by rw [← B1]; ring
  rw [B0'] at B1'
  have hexp : Real.exp r ^ 2 = 1 := by
    have := mul_right_cancel₀ hlam.ne' (B1'.trans (one_mul lam2).symm)
    exact this
  have hr0 : r = 0 := by
    have h1 : Real.exp r = 1 := by
      have hp := Real.exp_pos r
      nlinarith
    exact Real.exp_eq_one_iff r |>.mp h1
  have hCne : C ≠ 0 := by
    intro h; rw [h, norm_zero] at B0'; simp at B0'; linarith
  have hE1 : E < 1 := by
    have h1 : 0 < ‖C‖ ^ 2 * (1 - E ^ 2) := by rw [B0']; exact hlam
    have h2 : 0 < ‖C‖ ^ 2 := by positivity
    have h3 : 0 < 1 - E ^ 2 := by
      by_contra hc; rw [not_lt] at hc
      nlinarith
    nlinarith
  have hβ : 0 < β := by
    by_contra hc; rw [not_lt] at hc
    have : (1 : ℝ) ≤ E := by
      rw [hE]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    linarith
  -- tangency on the first side
  set t : ℝ := β + s * (1 - a) with ht
  set z : ℂ := C * (1 + s * I) with hz
  have hd : (1 + (s : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hzne : z ≠ 0 := mul_ne_zero hCne hd
  have key : ∀ ξ : ℝ, plVel C (-a + β * I) (spiral s ξ) * ((1 + s * I) * cexp (spiral s ξ))
      = (Real.exp ((r + 1) * ξ) : ℝ) * (z * cexp ((t * ξ : ℝ) * I)) := by
    intro ξ
    have : (-(a : ℂ) + β * I) * spiral s ξ + spiral s ξ
        = ((r + 1) * ξ : ℝ) + ((t * ξ : ℝ) : ℂ) * I := by
      simp only [spiral, hr, ht]; push_cast
      linear_combination ((β : ℂ) * s * ξ) * I_sq
    rw [plVel, hz]
    calc C * cexp ((-(a : ℂ) + β * I) * spiral s ξ) * ((1 + s * I) * cexp (spiral s ξ))
        = C * (1 + s * I) * cexp ((-(a : ℂ) + β * I) * spiral s ξ + spiral s ξ) := by
          rw [Complex.exp_add]; ring
      _ = _ := by rw [this, Complex.exp_add, ← ofReal_exp]; ring
  have ht0 : t = 0 := by
    by_contra hne
    apply hzne
    apply eq_zero_of_im_rot hne
    intro ξ
    have h := hT1 ξ
    rw [key ξ, im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  -- z is real
  have hzim : z.im = 0 := by
    have h := hT1 0
    rw [key 0] at h
    simpa using h
  have hzre : z.re ≠ 0 := by
    intro h; exact hzne (Complex.ext h hzim)
  -- tangency on the second side at ξ = 0
  have hsin : Real.sin (2 * Real.pi * a) = 0 := by
    have h := hT2 0
    have e : plVel C (-a + β * I) (spiral s 0 + 2 * Real.pi * I) * ((1 + s * I) * cexp (spiral s 0))
        = z * cexp ((-(2 * Real.pi * β) : ℝ) + ((-(2 * Real.pi * a) : ℝ) : ℂ) * I) := by
      have : (-(a : ℂ) + β * I) * (spiral s 0 + 2 * Real.pi * I)
          = ((-(2 * Real.pi * β) : ℝ) : ℂ) + ((-(2 * Real.pi * a) : ℝ) : ℂ) * I := by
        simp only [spiral]; push_cast
        linear_combination (2 * (Real.pi : ℂ) * β) * I_sq
      rw [plVel, this, hz]; simp [spiral]; ring
    rw [e, Complex.exp_add, ← ofReal_exp, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at h
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hzim)
    rw [hz'] at h
    have h2 : Real.sin (-(2 * Real.pi * a)) = 0 := by
      have h3 : z.re * (Real.exp (-(2 * Real.pi * β)) * Real.sin (-(2 * Real.pi * a))) = 0 := by
        have := h
        simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, add_im, add_re,
          I_re, I_im, mul_zero, mul_one, sub_zero, zero_add] at this
        linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hzre
      · exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
    rwa [Real.sin_neg, neg_eq_zero] at h2
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have ha : a = n / 2 := by
    have hpi := Real.pi_pos
    have : (n : ℝ) * Real.pi = (2 * a) * Real.pi := by rw [hn]; ring
    have := mul_right_cancel₀ hpi.ne' this
    linarith
  -- algebra
  have h1 : a = -(β * s) := by rw [hr] at hr0; linarith
  have h2 : β = -(s * (1 - a)) := by rw [ht] at ht0; linarith
  have hβ2 : β ^ 2 = a * (1 - a) := by
    have : β * β = -(β * s) * (1 - a) := by nlinarith
    rw [← h1] at this; nlinarith
  have hapos : 0 < a * (1 - a) := by rw [← hβ2]; positivity
  have ha0 : 0 < a := by
    by_contra hc; rw [not_lt] at hc
    nlinarith
  have ha1 : a < 1 := by
    by_contra hc; rw [not_lt] at hc
    nlinarith
  have hn1 : n = 1 := by
    have b1 : (0 : ℝ) < n := by rw [ha] at ha0; linarith
    have b2 : (n : ℝ) < 2 := by rw [ha] at ha1; linarith
    have c1 : (0 : ℤ) < n := by exact_mod_cast b1
    have c2 : n < 2 := by exact_mod_cast b2
    omega
  have ha' : a = 1 / 2 := by rw [ha, hn1]; norm_num
  have hβ' : β = 1 / 2 := by
    rw [ha'] at hβ2
    have : (β - 1 / 2) * (β + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  refine ⟨ha', hβ', ?_⟩
  rw [ha', hβ'] at h1
  linarith

/-- No slowly-turning member `a = 0` of the power-law family solves the local problem. -/
theorem no_powerLaw_with_a_zero {C : ℂ} {β s lam2 : ℝ} (hlam : 0 < lam2)
    (hT1 : ∀ ξ : ℝ, (plVel C (-(0 : ℝ) + β * I) (spiral s ξ)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hT2 : ∀ ξ : ℝ, (plVel C (-(0 : ℝ) + β * I) (spiral s ξ + 2 * Real.pi * I)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hB : ∀ ξ : ℝ, ‖plVel C (-(0 : ℝ) + β * I) (spiral s ξ)‖ ^ 2
        - ‖plVel C (-(0 : ℝ) + β * I) (spiral s ξ + 2 * Real.pi * I)‖ ^ 2 = lam2) :
    False := by
  have := (powerLaw_unique hlam hT1 hT2 hB).1
  norm_num at this

end

end BADE
