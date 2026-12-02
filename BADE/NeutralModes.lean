/-
  BADE, part T6 – the linearised edge problem has no neutral modes
  ================================================================

  Background (`Notizen/Kantenmoden-Papierrechnung.md`).  Linearising the local,
  scale-free edge problem about the Schmidt–Sparenberg state, a log-periodic
  perturbation of frequency `k` (a mode `φ^{ik}` in the velocity potential `φ`
  along the sheet) is described by two complex amplitudes `A`, `C`.  They have
  to satisfy two linear conditions:

    (Bernoulli)            A (u - g) + C (v - g) = 0
    (direction + welding)  -i (1 + i k) [ (A - C) - (A u - C v) ] = (g - 1)(A + C)

  with `g = e^{2π}`, `u = e^{-πk(1+i)}`, `v = e^{πk(1-i)}`.

  Proved here (no `sorry`):

  * `no_neutral_modes`   for real `k ≠ 0` the only solution is `A = C = 0`.

  So the Schmidt–Sparenberg state has no neutral (bounded, log-periodic)
  perturbations: it is linearly isolated among the scale-free solutions with
  bounded velocity.

  What is formalised is the linear system and its unique solvability.  The
  derivation of this system from the nonlinear problem is NOT formalised; it is
  a hand calculation, checked numerically against the nonlinear conditions
  (`Notizen/check_linearisation.py`: residuals of order `ε²` for the modes).
-/
import Mathlib

open Complex

namespace BADE

noncomputable section

/-- `g = e^{2π}`: the ratio of the squared speeds on the two sides of the
Schmidt–Sparenberg sheet. -/
def nmG : ℝ := Real.exp (2 * Real.pi)

/-- `u = e^{-πk(1+i)}` and `v = e^{πk(1-i)}`. -/
def nmU (k : ℝ) : ℂ := cexp ((-(Real.pi * k) : ℝ) * (1 + I))
def nmV (k : ℝ) : ℂ := cexp ((Real.pi * k : ℝ) * (1 - I))

/-- The linearised conditions for a log-periodic mode of frequency `k` with
amplitudes `A`, `C`. -/
def IsNeutralMode (k : ℝ) (A C : ℂ) : Prop :=
  A * (nmU k - nmG) + C * (nmV k - nmG) = 0 ∧
  -I * (1 + I * k) * ((A - C) - (A * nmU k - C * nmV k)) = (nmG - 1) * (A + C)

/-- `e^x + e^{-x} ≥ 2 + x²`. -/
theorem two_add_sq_le_exp_add_exp_neg (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 : |x / 2| ≤ |Real.sinh (x / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := sq_le_sq.mpr h1
  rw [Real.sinh_eq] at h2
  have e1 : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have key : ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2) ^ 2
      = (Real.exp (x / 2) ^ 2 + Real.exp (-(x / 2)) ^ 2
          - 2 * (Real.exp (x / 2) * Real.exp (-(x / 2)))) / 4 := by ring
  rw [key, e3, ← e1, ← e2] at h2
  linarith

/-- **No neutral modes.**  For real `k ≠ 0` the linearised edge problem about
the Schmidt–Sparenberg state has only the trivial solution. -/
theorem no_neutral_modes {k : ℝ} (hk : k ≠ 0) {A C : ℂ} (h : IsNeutralMode k A C) :
    A = 0 ∧ C = 0 := by
  obtain ⟨h1, h2⟩ := h
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set g : ℝ := nmG with hg
  have hg1 : 1 < g := by
    rw [hg, nmG]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  set a : ℝ := Real.exp (-(Real.pi * k)) with ha
  set b : ℝ := Real.exp (Real.pi * k) with hb
  set c : ℝ := Real.cos (Real.pi * k) with hc
  set s : ℝ := Real.sin (Real.pi * k) with hs
  set e : ℂ := (c : ℂ) - s * I with he
  set eb : ℂ := (c : ℂ) + s * I with heb
  have hu : nmU k = (a : ℂ) * e := by
    rw [nmU, mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [he, ha, hc, hs]
    push_cast
    ring
  have hv : nmV k = (b : ℂ) * e := by
    have : ((Real.pi * k : ℝ) : ℂ) * (1 - I)
        = ((Real.pi * k : ℝ) : ℂ) + ((-(Real.pi * k) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [nmV, this, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [he, hb, hc, hs]
    push_cast
    ring
  have hab : (a : ℂ) * (b : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ha, hb, ← Real.exp_add]
    simp
  have hee : e * eb = 1 := by
    have hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * k)
    simp only [he, heb]
    linear_combination hcs - (s : ℂ) ^ 2 * Complex.I_sq
  rw [hu, hv] at h1 h2
  -- the matrix of the system
  set m11 : ℂ := (a : ℂ) * e - g with hm11
  set m12 : ℂ := (b : ℂ) * e - g with hm12
  set m21 : ℂ := -I * (1 + I * k) * (1 - (a : ℂ) * e) - (g - 1) with hm21
  set m22 : ℂ := I * (1 + I * k) * (1 - (b : ℂ) * e) - (g - 1) with hm22
  have r1 : A * m11 + C * m12 = 0 := h1
  have r2 : A * m21 + C * m22 = 0 := by
    simp only [hm21, hm22]
    linear_combination h2
  have hdetA : (m11 * m22 - m12 * m21) * A = 0 := by
    linear_combination m22 * r1 - m12 * r2
  have hdetC : (m11 * m22 - m12 * m21) * C = 0 := by
    linear_combination m11 * r2 - m21 * r1
  -- the determinant, multiplied by the unimodular number `eb`
  set T : ℂ := I * (1 + I * k) * ((1 + g) * ((a : ℂ) + b) - 2 * e - 2 * g * eb)
      - (g - 1) * ((a : ℂ) - b) with hT
  have hdetT : (m11 * m22 - m12 * m21) * eb = T := by
    simp only [hm11, hm12, hm21, hm22, hT]
    linear_combination
      (I * (1 + I * k) * (((a : ℂ) + b) * (1 + g) - 2 * e * a * b) - (g - 1) * ((a : ℂ) - b)) * hee
        + (-2 * e * I * (1 + I * k)) * hab
  have hTim : T.im = (1 + g) * (a + b - 2 * c) + 2 * k * (g - 1) * s := by
    simp only [hT, he, heb]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  -- positivity of the imaginary part
  have hpos : 0 < (1 + g) * (a + b - 2 * c) + 2 * k * (g - 1) * s := by
    have hcosh : 2 + (Real.pi * k) ^ 2 ≤ b + a := two_add_sq_le_exp_add_exp_neg (Real.pi * k)
    have hc1 : c ≤ 1 := Real.cos_le_one _
    have hs1 : |s| ≤ |Real.pi * k| := Real.abs_sin_le_abs
    have hk2 : 0 < k ^ 2 := by positivity
    have hks : -(Real.pi * k ^ 2) ≤ k * s := by
      have h3 : |k * s| ≤ Real.pi * k ^ 2 := by
        rw [abs_mul]
        calc |k| * |s| ≤ |k| * |Real.pi * k| := mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
          _ = Real.pi * k ^ 2 := by
              rw [abs_mul, abs_of_pos hπ, ← mul_assoc, mul_comm |k| Real.pi, mul_assoc,
                abs_mul_abs_self, sq]
      linarith [neg_abs_le (k * s)]
    have h4 : (1 + g) * ((Real.pi * k) ^ 2) ≤ (1 + g) * (a + b - 2 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : 2 * (g - 1) * -(Real.pi * k ^ 2) ≤ 2 * (g - 1) * (k * s) :=
      mul_le_mul_of_nonneg_left hks (by linarith)
    have h6 : 0 < Real.pi * k ^ 2 * ((1 + g) * Real.pi - 2 * (g - 1)) := by
      apply mul_pos (by positivity)
      nlinarith
    nlinarith
  have hdet : m11 * m22 - m12 * m21 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdetT
    rw [← hdetT, Complex.zero_im] at hTim
    linarith
  exact ⟨(mul_eq_zero.mp hdetA).resolve_left hdet, (mul_eq_zero.mp hdetC).resolve_left hdet⟩

end

end BADE
