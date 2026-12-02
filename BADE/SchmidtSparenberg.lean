/-
BADE, building block 1: the Schmidt–Sparenberg spiral is an exact solution of the local
(plane, scale-free) edge problem.

Setting.  `ζ` is the complex distance from the disc edge, `q̄ = u - i v` the conjugate
velocity.  We work in the logarithmic coordinate `L = ln ζ = ξ + i θ` (`ξ = ln ρ`), i.e. on
the plane cut along the sheet:

* the sheet is the logarithmic spiral `θ = -ξ`  (`ρ = e^{-θ}`), in log-coordinates the line
  `L = (1 - i) ξ`;
* its two sides are `L = (1 - i) ξ` (outer, fast side) and `L = (1 - i) ξ + 2π i` (wake side);
* the fluid is the strip `0 ≤ ξ + θ < 2π`, which `exp` maps bijectively onto `ℂ \ {0}`.

The flow is `q̄ = C ζ^{-1/2 + i/2}` with `C = V (1 + i)/√2`.
-/
import Mathlib

open Complex

namespace BADE

noncomputable section

/-- The Schmidt–Sparenberg exponent `-a + iβ` with `a = β = 1/2`. -/
def ssExp : ℂ := -(1 / 2 : ℂ) + (1 / 2 : ℂ) * I

/-- Unit complex number giving the orientation of the flow. -/
def u0 : ℂ := (1 + I) / (Real.sqrt 2 : ℝ)

/-- Conjugate velocity `q̄ = u - i v` in the log-coordinate `L`; `V` is the speed on the
outer side of the sheet. -/
def ssVel (V : ℝ) (L : ℂ) : ℂ := V * u0 * cexp (ssExp * L)

/-- Complex potential `w`, with `dw/dζ = q̄`. -/
def ssPot (V : ℝ) (L : ℂ) : ℂ := V * u0 * cexp ((ssExp + 1) * L) / (ssExp + 1)

/-- The sheet in log-coordinates, parametrised by `ξ = ln ρ`. -/
def sheet (ξ : ℝ) : ℂ := (1 - I) * ξ

/-- The cut plane in log-coordinates. -/
def strip : Set ℂ := {L | 0 ≤ L.re + L.im ∧ L.re + L.im < 2 * Real.pi}

/-! ### Elementary identities -/

lemma sqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity

lemma sqrt2_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma u0_mul : u0 * (1 - I) = (Real.sqrt 2 : ℝ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt2_ne
  rw [u0, div_mul_eq_mul_div, div_eq_iff h, sqrt2_mul_self]
  linear_combination (-1 : ℂ) * I_sq

lemma norm_u0 : ‖u0‖ = 1 := by
  have h1 : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by
    have := Complex.norm_add_mul_I 1 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    simpa using this
  rw [u0, norm_div, h1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  exact div_self sqrt2_ne

lemma ssExp_add_one_ne : ssExp + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [ssExp] at this

lemma ssExp_mul_sheet (ξ : ℝ) : ssExp * sheet ξ = I * ξ := by
  simp only [ssExp, sheet]
  linear_combination (-(1 / 2 : ℂ) * ξ) * I_sq

lemma ssExp_add_one_mul_sheet (ξ : ℝ) : (ssExp + 1) * sheet ξ = ξ := by
  simp only [ssExp, sheet]
  linear_combination (-(1 / 2 : ℂ) * ξ) * I_sq

lemma exp_neg_pi_sub : cexp (-(Real.pi : ℂ) - Real.pi * I) = -(Real.exp (-Real.pi) : ℝ) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg (↑Real.pi * I), Complex.exp_pi_mul_I]
  rw [← ofReal_neg, ← ofReal_exp]; norm_num

lemma exp_ssExp_two_pi : cexp (ssExp * (2 * Real.pi * I)) = -(Real.exp (-Real.pi) : ℝ) := by
  rw [← exp_neg_pi_sub]; congr 1
  simp only [ssExp]
  linear_combination (Real.pi : ℂ) * I_sq

lemma exp_ssExp_add_one_two_pi :
    cexp ((ssExp + 1) * (2 * Real.pi * I)) = -(Real.exp (-Real.pi) : ℝ) := by
  have : (ssExp + 1) * (2 * Real.pi * I) = (-(Real.pi : ℂ) - Real.pi * I) + 2 * Real.pi * I := by
    simp only [ssExp]
    linear_combination (Real.pi : ℂ) * I_sq
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, exp_neg_pi_sub]

/-! ### 1. The flow is irrotational and solenoidal: `dw/dζ = q̄` -/

/-- `dw/dL = q̄ · ζ`, i.e. `dw/dζ = q̄` with `ζ = exp L`.  Both `w` and `q̄` are entire in `L`. -/
theorem ssPot_hasDerivAt (V : ℝ) (L : ℂ) :
    HasDerivAt (ssPot V) (ssVel V L * cexp L) L := by
  have h1 : HasDerivAt (fun L : ℂ => cexp ((ssExp + 1) * L))
      (cexp ((ssExp + 1) * L) * (ssExp + 1)) L := by
    have := (hasDerivAt_id L).const_mul (ssExp + 1)
    simpa using this.cexp
  have h2 := (h1.const_mul ((V : ℂ) * u0)).div_const (ssExp + 1)
  have e : ssVel V L * cexp L = (V : ℂ) * u0 * (cexp ((ssExp + 1) * L) * (ssExp + 1)) / (ssExp + 1) := by
    rw [ssVel, mul_assoc ((V : ℂ) * u0), ← Complex.exp_add]
    field_simp [ssExp_add_one_ne]
  rw [e]
  exact h2

/-! ### 2. Both sides of the sheet are streamlines -/

/-- Rotating once round the edge multiplies the velocity by `-e^{-π}`:
antiparallel, smaller by the factor `e^{-π}`. -/
theorem ssVel_add_two_pi (V : ℝ) (L : ℂ) :
    ssVel V (L + 2 * Real.pi * I) = -(Real.exp (-Real.pi) : ℝ) * ssVel V L := by
  simp only [ssVel, mul_add, Complex.exp_add, exp_ssExp_two_pi]; ring

theorem ssPot_add_two_pi (V : ℝ) (L : ℂ) :
    ssPot V (L + 2 * Real.pi * I) = -(Real.exp (-Real.pi) : ℝ) * ssPot V L := by
  simp only [ssPot, mul_add, Complex.exp_add, exp_ssExp_add_one_two_pi]; ring

/-- On the outer side of the sheet the potential is real: `w = √2 V ρ`. -/
theorem ssPot_sheet (V ξ : ℝ) :
    ssPot V (sheet ξ) = ((Real.sqrt 2 * V * Real.exp ξ : ℝ) : ℂ) := by
  have hne : (1 - I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : ssExp + 1 = (1 + I) / 2 := by simp only [ssExp]; ring
  rw [ssPot, ssExp_add_one_mul_sheet, h2, ← ofReal_exp]
  have hu : u0 / ((1 + I) / 2) = (Real.sqrt 2 : ℝ) := by
    have h3 : (1 + I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [div_eq_iff (div_ne_zero h3 two_ne_zero), ← u0_mul]
    field_simp
    linear_combination u0 * I_sq
  calc (V : ℂ) * u0 * (Real.exp ξ : ℝ) / ((1 + I) / 2)
      = (V : ℂ) * (Real.exp ξ : ℝ) * (u0 / ((1 + I) / 2)) := by ring
    _ = _ := by rw [hu]; push_cast; ring

/-- The outer side of the sheet is a streamline (`ψ = Im w = 0`). -/
theorem streamline_outer (V ξ : ℝ) : (ssPot V (sheet ξ)).im = 0 := by
  rw [ssPot_sheet]; exact ofReal_im _

/-- The wake side of the sheet is a streamline as well. -/
theorem streamline_wake (V ξ : ℝ) : (ssPot V (sheet ξ + 2 * Real.pi * I)).im = 0 := by
  rw [ssPot_add_two_pi, ssPot_sheet, ← ofReal_neg, ← ofReal_mul]; exact ofReal_im _

/-- Tangency on the outer side: `q̄ · τ` is real and positive, `τ = (1 - i) ζ` the tangent of
the spiral in the direction of increasing `ρ`.  The flow leaves the edge along the sheet. -/
theorem tangent_outer (V ξ : ℝ) :
    ssVel V (sheet ξ) * ((1 - I) * cexp (sheet ξ)) = ((Real.sqrt 2 * V * Real.exp ξ : ℝ) : ℂ) := by
  have h : ssVel V (sheet ξ) * ((1 - I) * cexp (sheet ξ))
      = (V : ℂ) * (u0 * (1 - I)) * cexp ((ssExp + 1) * sheet ξ) := by
    rw [ssVel, add_mul, one_mul, Complex.exp_add]; ring
  rw [h, u0_mul, ssExp_add_one_mul_sheet, ← ofReal_exp]; push_cast; ring

/-- Tangency on the wake side: `q̄ · τ` is real and negative.  The flow runs towards the edge. -/
theorem tangent_wake (V ξ : ℝ) :
    ssVel V (sheet ξ + 2 * Real.pi * I) * ((1 - I) * cexp (sheet ξ))
      = ((-(Real.exp (-Real.pi)) * (Real.sqrt 2 * V * Real.exp ξ) : ℝ) : ℂ) := by
  rw [ssVel_add_two_pi, mul_assoc, tangent_outer]; push_cast; ring

/-- The tangent vector used above really is the derivative of the spiral `ξ ↦ ζ(ξ)`. -/
theorem sheet_hasDerivAt (ξ : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (sheet x)) ((1 - I) * cexp (sheet ξ)) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => sheet x) (1 - I) ξ := by
    have := (ofRealCLM.hasDerivAt (x := ξ)).const_mul (1 - I : ℂ)
    simpa [sheet] using this
  have := h1.cexp
  rwa [mul_comm] at this

/-! ### 3. Speeds: bounded everywhere, constant along the sheet -/

theorem norm_ssVel {V : ℝ} (hV : 0 ≤ V) (L : ℂ) :
    ‖ssVel V L‖ = V * Real.exp (-(L.re + L.im) / 2) := by
  have hre : (ssExp * L).re = -(L.re + L.im) / 2 := by
    simp [ssExp]; ring
  rw [ssVel, norm_mul, norm_mul, norm_u0, Complex.norm_real, Real.norm_of_nonneg hV,
    Complex.norm_exp, hre, mul_one]

/-- Speed on the outer side of the sheet: the constant `V`. -/
theorem speed_outer {V : ℝ} (hV : 0 ≤ V) (ξ : ℝ) : ‖ssVel V (sheet ξ)‖ = V := by
  rw [norm_ssVel hV]; simp [sheet]

/-- Speed on the wake side of the sheet: the constant `e^{-π} V`. -/
theorem speed_wake {V : ℝ} (hV : 0 ≤ V) (ξ : ℝ) :
    ‖ssVel V (sheet ξ + 2 * Real.pi * I)‖ = Real.exp (-Real.pi) * V := by
  rw [ssVel_add_two_pi, norm_mul, speed_outer hV, ← ofReal_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- **Bounded velocity.**  In the whole cut plane, down to the edge, the speed lies between
`e^{-π} V` and `V`. -/
theorem speed_bounds {V : ℝ} (hV : 0 ≤ V) {L : ℂ} (hL : L ∈ strip) :
    Real.exp (-Real.pi) * V ≤ ‖ssVel V L‖ ∧ ‖ssVel V L‖ ≤ V := by
  obtain ⟨h0, h1⟩ := hL
  rw [norm_ssVel hV]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hV
  · calc V * Real.exp (-(L.re + L.im) / 2) ≤ V * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hV
      _ = V := by simp

/-- **Bounded sheet strength.**  The jump of the velocity across the sheet is
`(1 + e^{-π})` times the outer velocity; its magnitude is the constant `γ = (1 + e^{-π}) V`. -/
theorem sheet_strength {V : ℝ} (hV : 0 ≤ V) (ξ : ℝ) :
    ‖ssVel V (sheet ξ) - ssVel V (sheet ξ + 2 * Real.pi * I)‖ = (1 + Real.exp (-Real.pi)) * V := by
  have : ssVel V (sheet ξ) - ssVel V (sheet ξ + 2 * Real.pi * I)
      = ((1 + Real.exp (-Real.pi) : ℝ) : ℂ) * ssVel V (sheet ξ) := by
    rw [ssVel_add_two_pi]; push_cast; ring
  rw [this, norm_mul, speed_outer hV, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-! ### 4. The Bernoulli jump -/

/-- Outer speed that produces the jump `V_out² - V_in² = lam2`. -/
def ssSpeed (lam2 : ℝ) : ℝ := Real.sqrt (lam2 / (1 - Real.exp (-(2 * Real.pi))))

lemma one_sub_exp_pos : 0 < 1 - Real.exp (-(2 * Real.pi)) := by
  have : Real.exp (-(2 * Real.pi)) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos])
  linarith

lemma ssSpeed_nonneg (lam2 : ℝ) : 0 ≤ ssSpeed lam2 := Real.sqrt_nonneg _

lemma ssSpeed_sq {lam2 : ℝ} (h : 0 ≤ lam2) :
    ssSpeed lam2 ^ 2 = lam2 / (1 - Real.exp (-(2 * Real.pi))) :=
  Real.sq_sqrt (div_nonneg h one_sub_exp_pos.le)

/-- **Dynamic condition.**  With `V = ssSpeed lam2` the difference of the squared speeds on
the two sides of the sheet equals `lam2` at every point of the sheet. -/
theorem bernoulli_jump {lam2 : ℝ} (h : 0 ≤ lam2) (ξ : ℝ) :
    ‖ssVel (ssSpeed lam2) (sheet ξ)‖ ^ 2
      - ‖ssVel (ssSpeed lam2) (sheet ξ + 2 * Real.pi * I)‖ ^ 2 = lam2 := by
  rw [speed_outer (ssSpeed_nonneg _), speed_wake (ssSpeed_nonneg _), mul_pow, ssSpeed_sq h]
  have he : Real.exp (-Real.pi) ^ 2 = Real.exp (-(2 * Real.pi)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he]
  have := one_sub_exp_pos
  field_simp

/-! ### 5. The cut plane -/

/-- `exp` maps the strip bijectively onto the punctured plane: every point `ζ ≠ 0` has exactly
one log-coordinate in the strip, so `ssVel` defines a single-valued velocity field off the
sheet. -/
theorem strip_bijective {ζ : ℂ} (hζ : ζ ≠ 0) : ∃! L, L ∈ strip ∧ cexp L = ζ := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set ξ : ℝ := Real.log ‖ζ‖ with hξ
  set θ : ℝ := toIcoMod hp (-ξ) (Complex.arg ζ) with hθ
  have hmem := toIcoMod_mem_Ico hp (-ξ) (Complex.arg ζ)
  have hx0 : cexp ((ξ : ℂ) + θ * I) = ζ := by
    have hθ' : (θ : ℂ) = Complex.arg ζ - (toIcoDiv hp (-ξ) (Complex.arg ζ) : ℤ) * (2 * Real.pi) := by
      rw [hθ, toIcoMod]; push_cast; simp [zsmul_eq_mul]
    have : (ξ : ℂ) + θ * I = Complex.log ζ
        + ((-(toIcoDiv hp (-ξ) (Complex.arg ζ)) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hθ', Complex.log]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_log hζ, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨(ξ : ℂ) + θ * I, ⟨⟨?_, ?_⟩, hx0⟩, ?_⟩
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linarith [hmem.1]
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linarith [hmem.2]
  · rintro L ⟨⟨h0, h1⟩, hL⟩
    have hre : L.re = ξ := by
      have : ‖cexp L‖ = ‖ζ‖ := by rw [hL]
      rw [Complex.norm_exp] at this
      rw [hξ, ← this, Real.log_exp]
    have hx : cexp L = cexp ((ξ : ℂ) + θ * I) := by rw [hL, hx0]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
    have him : L.im = θ + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : n = 0 := by
      have h2 : (0:ℝ) ≤ ξ + (θ + n * (2 * Real.pi)) := by rw [← hre, ← him]; exact h0
      have h3 : ξ + (θ + n * (2 * Real.pi)) < 2 * Real.pi := by rw [← hre, ← him]; exact h1
      have a1 : (-1 : ℝ) < n := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [hmem.1, hmem.2, Real.pi_pos]
      have a2 : (n : ℝ) < 1 := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [hmem.1, hmem.2, Real.pi_pos]
      have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
      have b2 : n < 1 := by exact_mod_cast a2
      omega
    apply Complex.ext
    · simp [hre]
    · simp [him, hn0]

end

end BADE
