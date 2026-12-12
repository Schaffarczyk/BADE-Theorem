/-
  BADE – the first-order formula of the adiabatic law from the Plemelj representation
  ===================================================================================

  `Adiabatic.lean` takes the first-order formula of the note `BetzVortexSheet`
  (Sect. "The slowly turning spiral: the adiabatic law") as given:

      M + ½ = Re [h + B' K],   tangency  Im [h + B' K] = 0,
      h(κ) = 1/(1 - e^{-2πκ}),  K = (κ/2 - i) h''/a² + (1/(a ā) + 1/a²) h',
      a = 1 - iB,  κ = 2B/a,

  and proves from it `B'/B³ → -2` (`adiabatic_first_order`).  This file derives the
  formula from the Plemelj representation

      q̄(ζ)² = λ²/(2πi) ∫_sheet conj(dt)/(t - ζ)   (+ const).

  No `sorry`.

  The derivation.  At a sheet point `ζ₀ = ρ e^{iθ_s}` the sheet is expanded as
  `θ_s(ξ + u) = θ_s - B u - ½ β u²` (`β = B'`), i.e. `t(u) = ζ₀ exp φ(u)`,
  `φ(u) = a u - iβu²/2`.  Multiplied by `e^{2iϑ_s}` (ϑ_s the tangent angle at `ζ₀`) the
  Plemelj integrand becomes, in the variable `u`,

      P_β(u) = (a/ā) e^{ā u + iβu²/2} (ā + iβu) / (e^{φ(u)} - 1)        (`plemelj`)

  (`plemelj_integrand_eq`).  For `β = 0` and real `u` this is not integrable at
  `u → +∞` (it tends to `e^{2iBu}`); the constant of the Plemelj formula is fixed by
  rotating the path to `v = a u` and integrating over the line `Im v = -π`, on which
  the integrand decays at both ends and stays away from the poles `v = 2πik`.  Every
  line `Im v = -δ`, `0 < δ < 2π`, gives the same value; it is the boundary value on the
  side with `M + ½ = Re h` (the fast side of the note), while lines with `0 < δ' < 2π`
  above the real axis give `h - 1`, the other side (checked numerically, not in Lean).  With `s = ā/a = 1 + iκ` the base
  integrand is the kernel `f_s(v) = e^{sv}/(e^v - 1)` (`plF`).

  1. `plemeljBase_eq`: `(2πi)⁻¹ ∫_{Im v = -π} P₀ = h(κ)`.  On the line the integral
     is `-e^{-iπs} ∫_ℝ e^{sx}/(1 + e^x) dx`; the substitution `t = e^x/(1 + e^x)`
     turns it into the Beta integral `B(s, 1 - s) = Γ(s) Γ(1 - s) = π / sin(πs)`
     (`integral_exp_div_one_add_exp`).
  2. `plemelj_hasDerivAt`: the derivative of `P_β(u)` with respect to `β` at
     `β = 0`, i.e. the part of the integrand linear in `B'` (`plemeljD`).
  3. `plemeljFirst_eq`: `(2πi)⁻¹ ∫_{Im v = -π} ∂_β P = K`.  The `β`-part consists of
     the moments `v f_s`, `v² f_s` and of `v² g_s`, `g_s = e^{sv}e^v/(e^v - 1)²`.  The
     moments are the derivatives of the base integral with respect to `s`
     (differentiation under the integral, `hasDerivAt_plJ`), and
     `∫ v² g_s = s ∫ v² f_s + 2 ∫ v f_s` by parts (`plJg_eq`).
  4. `plemeljRate_eq`, `plemeljM_eq`: the rate and `M` given by tangency of
     `base + B' · first` are `adRate B` and `adM B` of `Adiabatic.lean`, for
     `0 < B < 1`; `adiabatic_from_plemelj`, `adiabatic_from_plemelj_M`: hence
     `B'/B³ → -2` and `M / (½ coth 2πB) → 1`.

  NOT proved: that the sheet of a solution of the inner problem follows the first-order
  formula, i.e. that the terms of order `B'²`, `B''` and the deviation of the sheet
  from its quadratic expansion far from `ζ₀` are negligible (the multiple-scale
  expansion has no error bound); and that the rotation of the path is the right
  regularization of the Plemelj integral of the actual sheet.  The conjectures in
  `AdiabaticStatement.lean` are unchanged.
-/
import BADE.Adiabatic

open Filter Topology Set Complex MeasureTheory

namespace BADE

noncomputable section

/-! ### 1. The integration line and the kernel -/

/-- The integration line `v = x - iπ` in the rotated variable `v = a u`. -/
def plLine (x : ℝ) : ℂ := (x : ℂ) - (Real.pi : ℂ) * I

theorem continuous_plLine : Continuous plLine := by
  unfold plLine
  fun_prop

theorem hasDerivAt_plLine (x : ℝ) : HasDerivAt plLine 1 x := by
  have h := ((hasDerivAt_id x).ofReal_comp).sub_const ((Real.pi : ℂ) * I)
  simp only [id, Complex.ofReal_one] at h
  exact h

theorem cexp_plLine (x : ℝ) : cexp (plLine x) = -((Real.exp x : ℝ) : ℂ) := by
  have h : cexp (-((Real.pi : ℂ) * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [plLine, sub_eq_add_neg, Complex.exp_add, h, Complex.ofReal_exp]
  ring

theorem plLine_den (x : ℝ) : cexp (plLine x) - 1 = -((Real.exp x + 1 : ℝ) : ℂ) := by
  rw [cexp_plLine]
  push_cast
  ring

theorem plLine_den_ne (x : ℝ) : cexp (plLine x) - 1 ≠ 0 := by
  rw [plLine_den, neg_ne_zero, Complex.ofReal_ne_zero]
  positivity

theorem norm_plLine_den (x : ℝ) : ‖cexp (plLine x) - 1‖ = Real.exp x + 1 := by
  rw [plLine_den, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem norm_plLine_le (x : ℝ) : ‖plLine x‖ ≤ |x| + Real.pi := by
  calc ‖plLine x‖ ≤ ‖(x : ℂ)‖ + ‖(Real.pi : ℂ) * I‖ := norm_sub_le _ _
    _ = |x| + Real.pi := by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem norm_cexp_mul_plLine (s : ℂ) (x : ℝ) :
    ‖cexp (s * plLine x)‖ = Real.exp (Real.pi * s.im) * Real.exp (s.re * x) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [plLine, Complex.mul_re]
  ring

/-- The kernel `f_s(v) = e^{sv} / (e^v - 1)` on the line. -/
def plF (s : ℂ) (x : ℝ) : ℂ := cexp (s * plLine x) / (cexp (plLine x) - 1)

/-- `g_s(v) = e^{sv} e^v / (e^v - 1)²` on the line. -/
def plG (s : ℂ) (x : ℝ) : ℂ :=
  cexp (s * plLine x) * cexp (plLine x) / (cexp (plLine x) - 1) ^ 2

/-- The moments `v^n f_s(v)`. -/
def plMom (n : ℕ) (s : ℂ) (x : ℝ) : ℂ := plLine x ^ n * plF s x

/-- `J_n(s) = ∫ v^n f_s(v)` over the line. -/
def plJ (n : ℕ) (s : ℂ) : ℂ := ∫ x, plMom n s x

theorem continuous_plF (s : ℂ) : Continuous (plF s) := by
  have h1 : Continuous fun x => cexp (s * plLine x) := by
    have := continuous_plLine
    fun_prop
  have h2 : Continuous fun x => cexp (plLine x) - 1 := by
    have := continuous_plLine
    fun_prop
  exact h1.div h2 plLine_den_ne

theorem continuous_plG (s : ℂ) : Continuous (plG s) := by
  have h1 : Continuous fun x => cexp (s * plLine x) * cexp (plLine x) := by
    have := continuous_plLine
    fun_prop
  have h2 : Continuous fun x => (cexp (plLine x) - 1) ^ 2 := by
    have := continuous_plLine
    fun_prop
  exact h1.div h2 fun x => pow_ne_zero 2 (plLine_den_ne x)

theorem continuous_plMom (n : ℕ) (s : ℂ) : Continuous (plMom n s) :=
  (continuous_plLine.pow n).mul (continuous_plF s)

/-! ### 2. Bounds and integrability -/

theorem norm_plF (s : ℂ) (x : ℝ) :
    ‖plF s x‖ = Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1)) := by
  rw [plF, norm_div, norm_cexp_mul_plLine, norm_plLine_den]
  ring

theorem norm_plG_le (s : ℂ) (x : ℝ) :
    ‖plG s x‖ ≤ Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1)) := by
  have hd : 0 < Real.exp x + 1 := by positivity
  have e : ‖plG s x‖ = Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1))
      * (Real.exp x / (Real.exp x + 1)) := by
    rw [plG, norm_div, norm_mul, norm_cexp_mul_plLine, norm_pow, norm_plLine_den, cexp_plLine,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    field_simp
  rw [e]
  have h1 : Real.exp x / (Real.exp x + 1) ≤ 1 := by
    rw [div_le_one hd]
    linarith
  have h2 : 0 ≤ Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1)) := by
    positivity
  calc _ ≤ Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1)) * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

/-- `e^{σx}/(1 + e^x) ≤ e^{-α|x|}` for `α ≤ σ ≤ 1 - α`. -/
theorem weight_le {σ α : ℝ} (h1 : α ≤ σ) (h2 : σ ≤ 1 - α) (x : ℝ) :
    Real.exp (σ * x) / (Real.exp x + 1) ≤ Real.exp (-α * |x|) := by
  have hd : 0 < Real.exp x + 1 := by positivity
  rw [div_le_iff₀ hd]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    calc Real.exp (σ * x) ≤ Real.exp (-α * x) * Real.exp x := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Real.exp (-α * x) * (Real.exp x + 1) := by
          have := Real.exp_pos (-α * x)
          nlinarith
  · rw [abs_of_nonpos hx]
    calc Real.exp (σ * x) ≤ Real.exp (-α * -x) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Real.exp (-α * -x) * (Real.exp x + 1) := by
          have := Real.exp_pos (-α * -x)
          have := Real.exp_pos x
          nlinarith

/-- `(|x| + π)^n e^{-α|x|} ≤ C (1 + x²)⁻¹`. -/
theorem poly_exp_le (n : ℕ) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (|x| + Real.pi) ^ n * Real.exp (-α * |x|) ≤
      ((n + 2).factorial / α ^ (n + 2) * Real.exp (α * Real.pi)) * (1 + x ^ 2)⁻¹ := by
  set y := |x| + Real.pi with hy_def
  have hy : 0 < y := by positivity
  have hpi := Real.two_le_pi
  have h1 : 1 + x ^ 2 ≤ y ^ 2 := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  have h2 := Real.pow_div_factorial_le_exp (x := α * y) (by positivity) (n + 2)
  have hf : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (α * y) = Real.exp (α * |x|) * Real.exp (α * Real.pi) := by
    rw [← Real.exp_add, hy_def]
    ring_nf
  have h3 : y ^ (n + 2) * Real.exp (-α * |x|) ≤
      (n + 2).factorial / α ^ (n + 2) * Real.exp (α * Real.pi) := by
    rw [div_le_iff₀ hf, mul_pow] at h2
    have he : Real.exp (-α * |x|) * Real.exp (α * |x|) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα _)]
    have hE := Real.exp_pos (-α * |x|)
    calc y ^ (n + 2) * Real.exp (-α * |x|) * α ^ (n + 2)
        = α ^ (n + 2) * y ^ (n + 2) * Real.exp (-α * |x|) := by ring
      _ ≤ Real.exp (α * y) * (n + 2).factorial * Real.exp (-α * |x|) :=
          mul_le_mul_of_nonneg_right h2 hE.le
      _ = (n + 2).factorial * Real.exp (α * Real.pi)
            * (Real.exp (-α * |x|) * Real.exp (α * |x|)) := by rw [hexp]; ring
      _ = _ := by rw [he]; ring
  have h4 : (1 + x ^ 2) * (|x| + Real.pi) ^ n * Real.exp (-α * |x|) ≤
      y ^ (n + 2) * Real.exp (-α * |x|) := by
    have hE := Real.exp_pos (-α * |x|)
    have : (1 + x ^ 2) * y ^ n ≤ y ^ 2 * y ^ n :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg hy.le n)
    calc (1 + x ^ 2) * (|x| + Real.pi) ^ n * Real.exp (-α * |x|)
        ≤ y ^ 2 * y ^ n * Real.exp (-α * |x|) := mul_le_mul_of_nonneg_right this hE.le
      _ = _ := by ring
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

theorem integrable_poly_exp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => (|x| + Real.pi) ^ n * Real.exp (-α * |x|)) := by
  refine (integrable_inv_one_add_sq.const_mul
    ((n + 2).factorial / α ^ (n + 2) * Real.exp (α * Real.pi))).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => (|x| + Real.pi) ^ n * Real.exp (-α * |x|))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact poly_exp_le n hα x

/-- A function bounded by `C (|x| + π)^n e^{-α|x|}` is integrable. -/
theorem integrable_of_le_poly_exp {F : ℝ → ℂ} (hF : Continuous F) (n : ℕ) {α C : ℝ}
    (hα : 0 < α) (hb : ∀ x, ‖F x‖ ≤ C * ((|x| + Real.pi) ^ n * Real.exp (-α * |x|))) :
    Integrable F :=
  ((integrable_poly_exp n hα).const_mul C).mono' hF.aestronglyMeasurable
    (Eventually.of_forall hb)

theorem norm_pow_plLine_le (n : ℕ) (x : ℝ) : ‖plLine x ^ n‖ ≤ (|x| + Real.pi) ^ n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_plLine_le x) n

theorem norm_plMom_le (n : ℕ) {s : ℂ} {α : ℝ} (h1 : α ≤ s.re) (h2 : s.re ≤ 1 - α) (x : ℝ) :
    ‖plMom n s x‖ ≤
      Real.exp (Real.pi * s.im) * ((|x| + Real.pi) ^ n * Real.exp (-α * |x|)) := by
  rw [plMom, norm_mul, norm_plF]
  have hw := weight_le h1 h2 x
  have hp := norm_pow_plLine_le n x
  have hE := Real.exp_pos (Real.pi * s.im)
  calc ‖plLine x ^ n‖ * (Real.exp (Real.pi * s.im) * (Real.exp (s.re * x) / (Real.exp x + 1)))
      ≤ (|x| + Real.pi) ^ n * (Real.exp (Real.pi * s.im) * Real.exp (-α * |x|)) := by
        gcongr
    _ = _ := by ring

theorem norm_plMomG_le (n : ℕ) {s : ℂ} {α : ℝ} (h1 : α ≤ s.re) (h2 : s.re ≤ 1 - α) (x : ℝ) :
    ‖plLine x ^ n * plG s x‖ ≤
      Real.exp (Real.pi * s.im) * ((|x| + Real.pi) ^ n * Real.exp (-α * |x|)) := by
  rw [norm_mul]
  have hw := weight_le h1 h2 x
  have hp := norm_pow_plLine_le n x
  have hg := norm_plG_le s x
  have hE := Real.exp_pos (Real.pi * s.im)
  calc ‖plLine x ^ n‖ * ‖plG s x‖
      ≤ (|x| + Real.pi) ^ n * (Real.exp (Real.pi * s.im) * Real.exp (-α * |x|)) := by
        gcongr
        exact hg.trans (by gcongr)
    _ = _ := by ring

/-- `α = min (Re s) (1 - Re s)`. -/
theorem strip_alpha {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    0 < min s.re (1 - s.re) ∧ min s.re (1 - s.re) ≤ s.re ∧ s.re ≤ 1 - min s.re (1 - s.re) := by
  refine ⟨lt_min hs0 (by linarith), min_le_left _ _, ?_⟩
  have := min_le_right s.re (1 - s.re)
  linarith

theorem integrable_plMom (n : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (plMom n s) := by
  obtain ⟨hα, h1, h2⟩ := strip_alpha hs0 hs1
  exact integrable_of_le_poly_exp (continuous_plMom n s) n hα (norm_plMom_le n h1 h2)

theorem integrable_plMomG (n : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun x => plLine x ^ n * plG s x) := by
  obtain ⟨hα, h1, h2⟩ := strip_alpha hs0 hs1
  exact integrable_of_le_poly_exp ((continuous_plLine.pow n).mul (continuous_plG s)) n hα
    (norm_plMomG_le n h1 h2)

/-! ### 3. Differentiation under the integral: the moments are derivatives -/

theorem hasDerivAt_plMom (n : ℕ) (s : ℂ) (x : ℝ) :
    HasDerivAt (fun s => plMom n s x) (plMom (n + 1) s x) s := by
  have h : HasDerivAt (fun s => plLine x ^ n * (cexp (s * plLine x) / (cexp (plLine x) - 1)))
      (plLine x ^ n * (cexp (s * plLine x) * plLine x / (cexp (plLine x) - 1))) s :=
    (((hasDerivAt_id s).mul_const (plLine x)).cexp.div_const _).const_mul _ |>.congr_deriv
      (by simp)
  refine h.congr_deriv ?_
  simp only [plMom, plF]
  ring

/-- `dJ_n/ds = J_{n+1}` in the strip `0 < Re s < 1`. -/
theorem hasDerivAt_plJ (n : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    HasDerivAt (plJ n) (plJ (n + 1) s) s := by
  set r := min s.re (1 - s.re) / 2 with hr_def
  have hr : 0 < r := by
    have := (strip_alpha hs0 hs1).1
    positivity
  have hball : ∀ z ∈ Metric.ball s r,
      r ≤ z.re ∧ z.re ≤ 1 - r ∧ z.im ≤ |s.im| + r := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre := (abs_re_le_norm (z - s)).trans hz.le
    have him := (abs_im_le_norm (z - s)).trans hz.le
    rw [Complex.sub_re, abs_le] at hre
    rw [Complex.sub_im, abs_le] at him
    have h1 := min_le_left s.re (1 - s.re)
    have h2 := min_le_right s.re (1 - s.re)
    refine ⟨by linarith, by linarith, ?_⟩
    have := le_abs_self s.im
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z x => plMom n z x) (F' := fun z x => plMom (n + 1) z x) (x₀ := s)
    (bound := fun x => Real.exp (Real.pi * (|s.im| + r)) *
      ((|x| + Real.pi) ^ (n + 1) * Real.exp (-r * |x|)))
    (Metric.ball_mem_nhds s hr)
    (Eventually.of_forall fun z => (continuous_plMom n z).aestronglyMeasurable)
    (integrable_plMom n hs0 hs1) (continuous_plMom (n + 1) s).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => by
      obtain ⟨h1, h2, h3⟩ := hball z hz
      refine (norm_plMom_le (n + 1) h1 h2 x).trans ?_
      gcongr)
    ((integrable_poly_exp (n + 1) hr).const_mul _)
    (Eventually.of_forall fun x z _ => hasDerivAt_plMom n z x)
  exact key.2

/-! ### 4. The base integral: the Beta integral -/

/-- The logistic substitution `t = e^x / (e^x + 1)`. -/
def logistic (x : ℝ) : ℝ := Real.exp x / (Real.exp x + 1)

theorem hasDerivAt_logistic (x : ℝ) :
    HasDerivAt logistic (Real.exp x / (Real.exp x + 1) ^ 2) x := by
  have hd : Real.exp x + 1 ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).add_const 1) hd
  refine h.congr_deriv ?_
  field_simp
  ring

theorem logistic_injective : Function.Injective logistic := by
  intro x y h
  simp only [logistic] at h
  have hx : Real.exp x + 1 ≠ 0 := by positivity
  have hy : Real.exp y + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hx hy] at h
  have : Real.exp x = Real.exp y := by linarith
  exact Real.exp_injective this

theorem logistic_image : logistic '' univ = Ioo 0 1 := by
  ext t
  simp only [image_univ, mem_range, mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : 0 < Real.exp x := Real.exp_pos x
    refine ⟨by unfold logistic; positivity, ?_⟩
    unfold logistic
    rw [div_lt_one (by positivity)]
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log (t / (1 - t)), ?_⟩
    have h2 : 0 < 1 - t := by linarith
    unfold logistic
    rw [Real.exp_log (by positivity)]
    field_simp
    ring

theorem cpow_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r : ℂ) ^ z = cexp ((Real.log r : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.ofReal_log hr.le]

/-- The integrand of the Beta integral after the logistic substitution. -/
theorem logistic_subst (s : ℂ) (x : ℝ) :
    |Real.exp x / (Real.exp x + 1) ^ 2| •
        ((logistic x : ℂ) ^ (s - 1) * (1 - (logistic x : ℂ)) ^ ((1 - s) - 1))
      = cexp (s * x) / ((Real.exp x + 1 : ℝ) : ℂ) := by
  have hE : 0 < Real.exp x := Real.exp_pos x
  have hD : 0 < Real.exp x + 1 := by positivity
  set L := Real.log (Real.exp x + 1) with hL
  have hl : 0 < logistic x := by unfold logistic; positivity
  have h1l : (1 - (logistic x : ℂ)) = ((1 / (Real.exp x + 1) : ℝ) : ℂ) := by
    have : 1 - logistic x = 1 / (Real.exp x + 1) := by
      unfold logistic
      field_simp
      ring
    rw [← this]
    push_cast
    ring
  have hlog1 : Real.log (logistic x) = x - L := by
    unfold logistic
    rw [Real.log_div hE.ne' hD.ne', Real.log_exp]
  have hlog2 : Real.log (1 / (Real.exp x + 1)) = -L := by
    rw [one_div, Real.log_inv]
  have hpre : |Real.exp x / (Real.exp x + 1) ^ 2| = Real.exp (x - 2 * L) := by
    rw [abs_of_pos (by positivity), Real.exp_sub, show 2 * L = L + L by ring, Real.exp_add, hL,
      Real.exp_log hD]
    ring
  have hden : ((Real.exp x + 1 : ℝ) : ℂ) = cexp (L : ℂ) := by
    rw [← Complex.ofReal_exp, hL, Real.exp_log hD]
  rw [hpre, h1l, cpow_of_pos hl, cpow_of_pos (by positivity), hlog1, hlog2, hden,
    Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- **The Beta integral**: `∫ e^{sx}/(1 + e^x) dx = Γ(s) Γ(1 - s) = π / sin(πs)`
for `0 < Re s < 1`. -/
theorem integral_exp_div_one_add_exp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x : ℝ, cexp (s * x) / ((Real.exp x + 1 : ℝ) : ℂ)
      = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
  have hcv := integral_image_eq_integral_abs_deriv_smul (f := logistic)
    (f' := fun x => Real.exp x / (Real.exp x + 1) ^ 2) MeasurableSet.univ
    (fun x _ => (hasDerivAt_logistic x).hasDerivWithinAt) logistic_injective.injOn
    (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ ((1 - s) - 1))
  rw [logistic_image, Measure.restrict_univ] at hcv
  simp_rw [logistic_subst] at hcv
  rw [← hcv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := s) (t := 1 - s) hs0
    (by rw [Complex.sub_re, Complex.one_re]; linarith)
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at hb
  rw [hb]
  rfl

/-- `J₀(s) = -e^{-iπs} π / sin(πs)`. -/
theorem plJ_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    plJ 0 s = -cexp (-((Real.pi : ℂ) * I * s)) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) := by
  have e : ∀ x : ℝ, plMom 0 s x =
      -cexp (-((Real.pi : ℂ) * I * s)) * (cexp (s * x) / ((Real.exp x + 1 : ℝ) : ℂ)) := by
    intro x
    have hx : cexp (s * plLine x) = cexp (-((Real.pi : ℂ) * I * s)) * cexp (s * x) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [plLine]
      ring
    rw [plMom, pow_zero, one_mul, plF, plLine_den, hx, div_neg, neg_mul, mul_div_assoc]
  rw [plJ, integral_congr_ae (Eventually.of_forall e), integral_const_mul,
    integral_exp_div_one_add_exp hs0 hs1]

/-! ### 5. `H(κ) = (2πi)⁻¹ J₀(1 + iκ)` is `h(κ)`, and its derivatives -/

/-- The region `Re κ > 0`, `0 < Im κ < 1` (contains `κ = 2B/(1 - iB)` for `0 < B < 1`). -/
def kapRegion : Set ℂ := {κ | 0 < κ.re ∧ 0 < κ.im ∧ κ.im < 1}

theorem isOpen_kapRegion : IsOpen kapRegion :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- `s = 1 + iκ`. -/
def kapS (κ : ℂ) : ℂ := 1 + I * κ

theorem kapS_re (κ : ℂ) : (kapS κ).re = 1 - κ.im := by simp [kapS]; ring

theorem kapS_strip {κ : ℂ} (hκ : κ ∈ kapRegion) : 0 < (kapS κ).re ∧ (kapS κ).re < 1 := by
  obtain ⟨-, h1, h2⟩ := hκ
  rw [kapS_re]
  constructor <;> linarith

theorem hasDerivAt_kapS (κ : ℂ) : HasDerivAt kapS I κ := by
  have := ((hasDerivAt_id κ).const_mul I).const_add 1
  simp only [id, mul_one] at this
  exact this

/-- `H(κ) = (2πi)⁻¹ J₀(1 + iκ)`. -/
def plH (κ : ℂ) : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * plJ 0 (kapS κ)

def plH' (κ : ℂ) : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * (plJ 1 (kapS κ) * I)

def plH'' (κ : ℂ) : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹ * (plJ 2 (kapS κ) * I * I)

theorem hasDerivAt_plH {κ : ℂ} (hκ : κ ∈ kapRegion) : HasDerivAt plH (plH' κ) κ := by
  obtain ⟨h0, h1⟩ := kapS_strip hκ
  exact ((hasDerivAt_plJ 0 h0 h1).comp κ (hasDerivAt_kapS κ)).const_mul _

theorem hasDerivAt_plH' {κ : ℂ} (hκ : κ ∈ kapRegion) : HasDerivAt plH' (plH'' κ) κ := by
  obtain ⟨h0, h1⟩ := kapS_strip hκ
  have h := (((hasDerivAt_plJ 1 h0 h1).comp κ (hasDerivAt_kapS κ)).mul_const I).const_mul
    (2 * (Real.pi : ℂ) * I)⁻¹
  exact h

theorem adE_ne_one {κ : ℂ} (hκ : κ ∈ kapRegion) : adE κ ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [adE, Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hn
  have hre : (-(2 * (Real.pi : ℂ) * κ)).re = -(2 * Real.pi * κ.re) := by simp [Complex.mul_re]
  rw [hre] at hn
  have := hκ.1
  nlinarith [Real.pi_pos]

theorem one_sub_adE_ne {κ : ℂ} (hκ : κ ∈ kapRegion) : 1 - adE κ ≠ 0 :=
  sub_ne_zero.mpr (adE_ne_one hκ).symm

/-- **The base integral is `h(κ)`.** -/
theorem plH_eq {κ : ℂ} (hκ : κ ∈ kapRegion) : plH κ = adH κ := by
  obtain ⟨h0, h1⟩ := kapS_strip hκ
  rw [plH, plJ_zero h0 h1, adH]
  set E := cexp ((Real.pi : ℂ) * I * kapS κ) with hE_def
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE2 : adE κ = E ^ 2 := by
    rw [adE, hE_def, ← Complex.exp_nat_mul]
    have : cexp (2 * (Real.pi : ℂ) * I) = 1 := Complex.exp_two_pi_mul_I
    rw [show ((2 : ℕ) : ℂ) * ((Real.pi : ℂ) * I * kapS κ)
        = 2 * (Real.pi : ℂ) * I + -(2 * (Real.pi : ℂ) * κ) by
          simp only [kapS]; push_cast; ring_nf; rw [I_sq]; ring,
      Complex.exp_add, this, one_mul]
  have hEi : cexp (-((Real.pi : ℂ) * I * kapS κ)) = E⁻¹ := by rw [Complex.exp_neg]
  have hsin : Complex.sin ((Real.pi : ℂ) * kapS κ) = (E⁻¹ - E) * I / 2 := by
    rw [Complex.sin, hE_def, ← Complex.exp_neg]
    congr 3 <;> ring_nf
  have hne : E⁻¹ - E ≠ 0 := by
    intro h
    apply one_sub_adE_ne hκ
    rw [hE2]
    have : E⁻¹ = E := sub_eq_zero.mp h
    calc 1 - E ^ 2 = E * (E⁻¹ - E) := by field_simp
      _ = 0 := by rw [h, mul_zero]
  have hne2 : 1 - E ^ 2 ≠ 0 := by rw [← hE2]; exact one_sub_adE_ne hκ
  rw [hEi, hsin, hE2]
  have hpi := pi_ne_zero'
  field_simp
  ring_nf
  rw [I_sq]

theorem plH_eventuallyEq {κ : ℂ} (hκ : κ ∈ kapRegion) : plH =ᶠ[𝓝 κ] adH :=
  Filter.eventually_of_mem (isOpen_kapRegion.mem_nhds hκ) fun _ h => plH_eq h

theorem plH'_eq {κ : ℂ} (hκ : κ ∈ kapRegion) : plH' κ = adH' κ := by
  have h1 := hasDerivAt_plH hκ
  have h2 := (hasDerivAt_adH (one_sub_adE_ne hκ)).congr_of_eventuallyEq (plH_eventuallyEq hκ)
  exact h1.unique h2

theorem plH''_eq {κ : ℂ} (hκ : κ ∈ kapRegion) : plH'' κ = adH'' κ := by
  have h1 := hasDerivAt_plH' hκ
  have hev : plH' =ᶠ[𝓝 κ] adH' :=
    Filter.eventually_of_mem (isOpen_kapRegion.mem_nhds hκ) fun _ h => plH'_eq h
  have h2 := (hasDerivAt_adH' (one_sub_adE_ne hκ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-! ### 6. Integration by parts: `∫ v² g_s = s J₂ + 2 J₁` -/

theorem hasDerivAt_plF (s : ℂ) (x : ℝ) :
    HasDerivAt (plF s) (s * plF s x - plG s x) x := by
  have hl := hasDerivAt_plLine x
  have hN : HasDerivAt (fun x => cexp (s * plLine x)) (cexp (s * plLine x) * (s * 1)) x :=
    (hl.const_mul s).cexp
  have hD : HasDerivAt (fun x => cexp (plLine x) - 1) (cexp (plLine x) * 1) x :=
    hl.cexp.sub_const 1
  have h := hN.div hD (plLine_den_ne x)
  refine h.congr_deriv ?_
  have hd := plLine_den_ne x
  simp only [plF, plG]
  field_simp

theorem plJg_eq {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x, plLine x ^ 2 * plG s x = s * plJ 2 s + 2 * plJ 1 s := by
  have hu : ∀ x, HasDerivAt (fun x => plLine x ^ 2) (2 * plLine x) x := by
    intro x
    have := (hasDerivAt_pow 2 (plLine x)).comp x (hasDerivAt_plLine x)
    refine this.congr_deriv ?_
    simp
  have i2 := integrable_plMom 2 hs0 hs1
  have i1 := integrable_plMom 1 hs0 hs1
  have ig := integrable_plMomG 2 hs0 hs1
  have huv' : Integrable (fun x => plLine x ^ 2 * (s * plF s x - plG s x)) := by
    have : (fun x => plLine x ^ 2 * (s * plF s x - plG s x))
        = fun x => s * plMom 2 s x - plLine x ^ 2 * plG s x := by
      funext x; simp only [plMom]; ring
    rw [this]
    exact (i2.const_mul s).sub ig
  have hu'v : Integrable (fun x => 2 * plLine x * plF s x) := by
    have : (fun x => 2 * plLine x * plF s x) = fun x => 2 * plMom 1 s x := by
      funext x; simp only [plMom, pow_one]; ring
    rw [this]
    exact i1.const_mul 2
  have huv : Integrable (fun x => plLine x ^ 2 * plF s x) := i2
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x)
    (fun x _ => hasDerivAt_plF s x) huv' hu'v huv
  have e1 : ∫ x, plLine x ^ 2 * (s * plF s x - plG s x)
      = s * plJ 2 s - ∫ x, plLine x ^ 2 * plG s x := by
    rw [plJ, ← integral_const_mul, ← integral_sub (i2.const_mul s) ig]
    congr 1
    funext x
    simp only [plMom]
    ring
  have e2 : ∫ x, 2 * plLine x * plF s x = 2 * plJ 1 s := by
    rw [plJ, ← integral_const_mul]
    congr 1
    funext x
    simp only [plMom, pow_one]
    ring
  rw [e1, e2] at ibp
  linear_combination -ibp

/-! ### 7. The Plemelj integrand of the quadratic sheet and its `B'`-derivative -/

/-- `ā = 1 + iB`. -/
theorem conj_adA (B : ℝ) : (starRingEnd ℂ) (adA B) = 1 + (B : ℂ) * I := by
  simp [adA, Complex.conj_ofReal]

/-- `φ(u) = a u - iβu²/2`: the sheet near `ζ₀` is `t(u) = ζ₀ e^{φ(u)}`, `u = ln(ρ/ρ₀)`,
for `θ_s(ξ₀ + u) = θ_s(ξ₀) - B u - ½ β u²`. -/
def plPhi (B : ℝ) (β : ℂ) (u : ℂ) : ℂ := adA B * u - I * β * u ^ 2 / 2

/-- **The Plemelj integrand**, multiplied by `e^{2iϑ_s}`, in the variable `u`:
`(a/ā) e^{ā u + iβu²/2} (ā + iβu) / (e^{φ(u)} - 1)`. -/
def plemelj (B : ℝ) (β : ℂ) (u : ℂ) : ℂ :=
  adA B / (1 + (B : ℂ) * I) *
    (cexp ((1 + (B : ℂ) * I) * u + I * β * u ^ 2 / 2) * ((1 + (B : ℂ) * I) + I * β * u)
      / (cexp (plPhi B β u) - 1))

/-- The sheet `t(u) = ζ₀ e^{φ(u)}` (real `u`). -/
def plSheet (ζ₀ : ℂ) (B β : ℝ) (u : ℝ) : ℂ := ζ₀ * cexp (plPhi B β u)

/-- Its tangent `t'(u) = ζ₀ e^{φ(u)} (a - iβu)`. -/
def plTangent (ζ₀ : ℂ) (B β : ℝ) (u : ℝ) : ℂ := ζ₀ * cexp (plPhi B β u) * (adA B - I * β * u)

theorem hasDerivAt_plSheet (ζ₀ : ℂ) (B β u : ℝ) :
    HasDerivAt (plSheet ζ₀ B β) (plTangent ζ₀ B β u) u := by
  have hφ : HasDerivAt (fun w : ℂ => plPhi B β w) (adA B - I * β * u) (u : ℂ) := by
    have h := ((hasDerivAt_id (u : ℂ)).const_mul (adA B)).sub
      (((hasDerivAt_id (u : ℂ)).pow 2).const_mul (I * β) |>.div_const 2)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h := (hφ.cexp.const_mul ζ₀).comp_ofReal
  refine h.congr_deriv ?_
  simp only [plTangent]
  ring

/-- **The integrand is the Plemelj integrand.**  For the sheet `t(u) = ζ₀ e^{φ(u)}`,
`e^{2iϑ_s} = t'(0)/conj t'(0)` times `conj(t'(u)) / (t(u) - ζ₀)` is `plemelj B β u`. -/
theorem plemelj_integrand_eq {ζ₀ : ℂ} (hζ : ζ₀ ≠ 0) (B β u : ℝ)
    (hu : cexp (plPhi B β u) ≠ 1) :
    plTangent ζ₀ B β 0 / (starRingEnd ℂ) (plTangent ζ₀ B β 0)
        * ((starRingEnd ℂ) (plTangent ζ₀ B β u) / (plSheet ζ₀ B β u - ζ₀))
      = plemelj B β u := by
  have hconjphi : (starRingEnd ℂ) (plPhi B β u)
      = (1 + (B : ℂ) * I) * u + I * β * u ^ 2 / 2 := by
    simp only [plPhi, adA, map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal,
      Complex.conj_I, map_one, map_ofNat]
    ring
  have hconjt : (starRingEnd ℂ) (plTangent ζ₀ B β u)
      = (starRingEnd ℂ) ζ₀ * cexp ((1 + (B : ℂ) * I) * u + I * β * u ^ 2 / 2)
        * ((1 + (B : ℂ) * I) + I * β * u) := by
    simp only [plTangent, map_mul, map_sub, ← Complex.exp_conj, hconjphi, adA,
      Complex.conj_ofReal, Complex.conj_I, map_one]
    ring
  have h0 : plTangent ζ₀ B β 0 = ζ₀ * adA B := by
    simp [plTangent, plPhi]
  have hc0 : (starRingEnd ℂ) (plTangent ζ₀ B β 0) = (starRingEnd ℂ) ζ₀ * (1 + (B : ℂ) * I) := by
    rw [h0, map_mul, conj_adA]
  have hcz : (starRingEnd ℂ) ζ₀ ≠ 0 := (map_ne_zero _).mpr hζ
  have hab : (1 + (B : ℂ) * I) ≠ 0 := by
    rw [← conj_adA]; exact (map_ne_zero _).mpr (adA_ne_zero B)
  have hden : plSheet ζ₀ B β u - ζ₀ = ζ₀ * (cexp (plPhi B β u) - 1) := by
    simp only [plSheet]; ring
  have hd : cexp (plPhi B β u) - 1 ≠ 0 := sub_ne_zero.mpr hu
  rw [hconjt, h0, hden, plemelj, map_mul, conj_adA]
  field_simp

/-- The `β`-derivative of the integrand at `β = 0`, with `F = e^{āu}`, `E = e^{au}`,
`D = E - 1`. -/
def plemeljD (B : ℝ) (u : ℂ) : ℂ :=
  adA B / (1 + (B : ℂ) * I) *
    (I * u ^ 2 / 2 * (1 + (B : ℂ) * I) * cexp ((1 + (B : ℂ) * I) * u)
        / (cexp (adA B * u) - 1)
      + I * u * cexp ((1 + (B : ℂ) * I) * u) / (cexp (adA B * u) - 1)
      + (1 + (B : ℂ) * I) * cexp ((1 + (B : ℂ) * I) * u) * cexp (adA B * u) * (I * u ^ 2 / 2)
        / (cexp (adA B * u) - 1) ^ 2)

/-- **The part of the integrand linear in `B'`.** -/
theorem plemelj_hasDerivAt (B : ℝ) {u : ℂ} (hu : cexp (adA B * u) ≠ 1) :
    HasDerivAt (fun β : ℝ => plemelj B β u) (plemeljD B u) 0 := by
  set c : ℂ := 1 + (B : ℂ) * I
  have hN1 : HasDerivAt (fun β : ℂ => cexp (c * u + I * β * u ^ 2 / 2))
      (cexp (c * u + I * 0 * u ^ 2 / 2) * (I * u ^ 2 / 2)) 0 := by
    have h : HasDerivAt (fun β : ℂ => c * u + I * β * u ^ 2 / 2) (I * u ^ 2 / 2) 0 := by
      have := (((hasDerivAt_id (0 : ℂ)).const_mul I).mul_const (u ^ 2)).div_const 2
      refine (this.const_add (c * u)).congr_deriv ?_
      simp
    exact h.cexp
  have hN2 : HasDerivAt (fun β : ℂ => c + I * β * u) (I * u) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul I).mul_const u).const_add c
    refine this.congr_deriv ?_
    simp
  have hD : HasDerivAt (fun β : ℂ => cexp (plPhi B β u) - 1)
      (cexp (plPhi B 0 u) * (-(I * u ^ 2 / 2))) 0 := by
    have h : HasDerivAt (fun β : ℂ => plPhi B β u) (-(I * u ^ 2 / 2)) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).const_mul I).mul_const (u ^ 2)).div_const 2)
      refine ((this.const_sub (adA B * u))).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp
      · exact Eventually.of_forall fun β => by simp [plPhi]
    exact h.cexp.sub_const 1
  have hphi0 : plPhi B 0 u = adA B * u := by simp [plPhi]
  have hd0 : cexp (plPhi B 0 u) - 1 ≠ 0 := by rw [hphi0]; exact sub_ne_zero.mpr hu
  have h := ((hN1.mul hN2).div hD hd0).const_mul (adA B / c)
  have h' := h.comp_ofReal (z := 0)
  refine h'.congr_deriv ?_
  have hc0 : c ≠ 0 := by
    simp only [c]; rw [← conj_adA]; exact (map_ne_zero _).mpr (adA_ne_zero B)
  simp only [plemeljD, hphi0, Pi.mul_apply, mul_zero, zero_mul, zero_div, add_zero]
  simp only [c] at hc0 ⊢
  have hD0 : cexp (adA B * u) - 1 ≠ 0 := sub_ne_zero.mpr hu
  field_simp
  ring

/-! ### 8. The integrals over the line `v = a u`, `Im v = -π` -/

/-- **Base term**: `(2πi)⁻¹ ∫ P₀(v/a) dv/a` over the line `Im v = -π`. -/
def plemeljBase (B : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x : ℝ, plemelj B 0 (plLine x / adA B) / adA B

/-- **First-order term**: `(2πi)⁻¹ ∫ ∂_β P(v/a) dv/a` over the same line. -/
def plemeljFirst (B : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x : ℝ, plemeljD B (plLine x / adA B) / adA B

/-- `s = ā/a = 1 + iκ`. -/
theorem kapS_adKappa (B : ℝ) : kapS (adKappa B) = (1 + (B : ℂ) * I) / adA B := by
  have ha := adA_ne_zero B
  rw [eq_div_iff ha, kapS, adKappa]
  field_simp
  rw [adA]
  ring

theorem adKappa_mem {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) : adKappa B ∈ kapRegion := by
  have hre : (adKappa B).re = 2 * B / (1 + B ^ 2) := by
    rw [adKappa_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have him : (adKappa B).im = 2 * B ^ 2 / (1 + B ^ 2) := by
    rw [adKappa_eq, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
  have hd : 0 < 1 + B ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; positivity
  · rw [him]; positivity
  · rw [him, div_lt_one hd]; nlinarith

theorem plemelj_zero_line (B : ℝ) (x : ℝ) :
    plemelj B 0 (plLine x / adA B) / adA B = plF (kapS (adKappa B)) x := by
  have ha := adA_ne_zero B
  have hc : (1 + (B : ℂ) * I) ≠ 0 := by
    rw [← conj_adA]; exact (map_ne_zero _).mpr ha
  have hphi : plPhi B 0 (plLine x / adA B) = plLine x := by
    simp only [plPhi]; field_simp; ring
  rw [plemelj, hphi, plF, kapS_adKappa]
  have hd := plLine_den_ne x
  simp only [mul_zero, zero_mul, zero_div, add_zero]
  rw [show (1 + (B : ℂ) * I) * (plLine x / adA B) = (1 + (B : ℂ) * I) / adA B * plLine x by
    ring]
  field_simp

theorem plemeljD_line (B : ℝ) (x : ℝ) :
    plemeljD B (plLine x / adA B) / adA B =
      I / (2 * adA B ^ 2) * plMom 2 (kapS (adKappa B)) x
        + I / (adA B * (1 + (B : ℂ) * I)) * plMom 1 (kapS (adKappa B)) x
        + I / (2 * adA B ^ 2) * (plLine x ^ 2 * plG (kapS (adKappa B)) x) := by
  have ha := adA_ne_zero B
  have hc : (1 + (B : ℂ) * I) ≠ 0 := by
    rw [← conj_adA]; exact (map_ne_zero _).mpr ha
  have hau : adA B * (plLine x / adA B) = plLine x := by field_simp
  have hcu : (1 + (B : ℂ) * I) * (plLine x / adA B) = (1 + (B : ℂ) * I) / adA B * plLine x := by
    ring
  rw [plemeljD, hau, hcu, plMom, plMom, plF, plG, kapS_adKappa]
  have hd := plLine_den_ne x
  field_simp

/-- **The base term is `h(κ)`** (for `0 < B < 1`). -/
theorem plemeljBase_eq {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) :
    plemeljBase B = adH (adKappa B) := by
  rw [plemeljBase, integral_congr_ae (Eventually.of_forall (plemelj_zero_line B)),
    ← plH_eq (adKappa_mem hB0 hB1), plH, plJ]
  congr 2
  funext x
  simp [plMom]

/-- **The first-order term is `K`** (for `0 < B < 1`). -/
theorem plemeljFirst_eq {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) :
    plemeljFirst B = adK B := by
  have hκ := adKappa_mem hB0 hB1
  obtain ⟨h0, h1⟩ := kapS_strip hκ
  set s := kapS (adKappa B) with hs
  have i2 := integrable_plMom 2 h0 h1
  have i1 := integrable_plMom 1 h0 h1
  have ig := integrable_plMomG 2 h0 h1
  have hf : (fun x : ℝ => plemeljD B (plLine x / adA B) / adA B) = fun x =>
      (I / (2 * adA B ^ 2) * plMom 2 s x + I / (adA B * (1 + (B : ℂ) * I)) * plMom 1 s x)
        + I / (2 * adA B ^ 2) * (plLine x ^ 2 * plG s x) := funext (plemeljD_line B)
  have hint : ∫ x : ℝ, plemeljD B (plLine x / adA B) / adA B
      = I / (2 * adA B ^ 2) * plJ 2 s + I / (adA B * (1 + (B : ℂ) * I)) * plJ 1 s
        + I / (2 * adA B ^ 2) * (s * plJ 2 s + 2 * plJ 1 s) := by
    have iA : Integrable (fun x => I / (2 * adA B ^ 2) * plMom 2 s x
        + I / (adA B * (1 + (B : ℂ) * I)) * plMom 1 s x) := (i2.const_mul _).add (i1.const_mul _)
    rw [hf, integral_add iA (ig.const_mul _),
      integral_add (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, plJg_eq h0 h1, plJ, plJ]
  have hH' := plH'_eq hκ
  have hH'' := plH''_eq hκ
  rw [plH'] at hH'
  rw [plH''] at hH''
  rw [plemeljFirst, hint, adK, ← hH', ← hH'', conj_adA]
  have hsκ : s = 1 + I * adKappa B := rfl
  have ha := adA_ne_zero B
  have hc : (1 + (B : ℂ) * I) ≠ 0 := by
    rw [← conj_adA]; exact (map_ne_zero _).mpr ha
  have hpi := pi_ne_zero'
  rw [hsκ]
  simp only [kapS]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-! ### 9. Tangency gives the adiabatic law -/

/-- The rate `B'` for which `Im (base + B' · first) = 0`. -/
def plemeljRate (B : ℝ) : ℝ := -(plemeljBase B).im / (plemeljFirst B).im

/-- `M` from `M + ½ = Re (base + B' · first)`. -/
def plemeljM (B : ℝ) : ℝ :=
  (plemeljBase B).re + plemeljRate B * (plemeljFirst B).re - 1 / 2

theorem plemeljRate_eq {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) : plemeljRate B = adRate B := by
  rw [plemeljRate, adRate, plemeljBase_eq hB0 hB1, plemeljFirst_eq hB0 hB1]

theorem plemeljM_eq {B : ℝ} (hB0 : 0 < B) (hB1 : B < 1) : plemeljM B = adM B := by
  rw [plemeljM, adM, plemeljRate_eq hB0 hB1, plemeljBase_eq hB0 hB1, plemeljFirst_eq hB0 hB1]

/-- Tangency: `Im (base + β · first) = 0` exactly for `β = plemeljRate B`. -/
theorem plemelj_tangency (B β : ℝ) (hK : (plemeljFirst B).im ≠ 0) :
    (plemeljBase B + β * plemeljFirst B).im = 0 ↔ β = plemeljRate B := by
  rw [Complex.add_im, Complex.im_ofReal_mul, plemeljRate]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

theorem eventually_mem_Ioo_one : ∀ᶠ B in 𝓝[>] (0 : ℝ), B ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

/-- **The adiabatic law from the Plemelj representation**: the rate given by tangency
of the first-order Plemelj integral satisfies `B'/B³ → -2` as `B → 0⁺`. -/
theorem adiabatic_from_plemelj :
    Tendsto (fun B => plemeljRate B / B ^ 3) (𝓝[>] 0) (𝓝 (-2)) := by
  refine adiabatic_first_order.congr' ?_
  filter_upwards [eventually_mem_Ioo_one] with B hB
  rw [plemeljRate_eq hB.1 hB.2]

/-- **Speeds**: `M / (½ coth 2πB) → 1`. -/
theorem adiabatic_from_plemelj_M :
    Tendsto (fun B => plemeljM B / (Real.cosh (2 * Real.pi * B) / (2 * Real.sinh (2 * Real.pi * B))))
      (𝓝[>] 0) (𝓝 1) := by
  refine adiabatic_first_order_M.congr' ?_
  filter_upwards [eventually_mem_Ioo_one] with B hB
  rw [plemeljM_eq hB.1 hB.2]

end

end BADE
