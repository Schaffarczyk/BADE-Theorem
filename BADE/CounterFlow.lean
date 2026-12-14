/-
  BADE – co- and counter-directional one-sided velocities on the sheet
  ====================================================================

  No `sorry`.  A correction to `TransitTime.lean`.  There the bound `γ ≤ 2√2/3` was
  proved under the named hypothesis `CoDirectionalOnSheet F` (the velocity on the wake
  side is a NON-NEGATIVE multiple of the outer one).  That hypothesis is expected to
  FAIL near the edge: in the Schmidt–Sparenberg spiral one turn round the edge
  multiplies the velocity by `-e^{-π}` (`ssVel_add_two_pi`), so on the sheet the
  wake-side velocity is opposed to the outer one.  Numerical evidence (manuscript in
  preparation) shows one stagnation point of the wake-side flow on the sheet, with
  co-direction on one side of it and counter-direction on the other.  This file
  treats both orientations.

  Part A, real algebra.  For `a, b ≥ 0`, `a² - b² = 8/9`:
  `(a + b) · (a - b)/2 = 4/9`, `a + b ≥ 2√2/3`, and `a + b = 2√2/3 ↔ b = 0`.

  Part B, collinearity is PROVED.  `CollinearOnSheet F`: `v⁻ = c • v⁺` for some real `c`
  of either sign.  `IsBetzFlow.collinearOnSheet`: both one-sided velocities are
  orthogonal to the normal (`sheet_tangentPlus`, `sheet_tangentMinus`), the normal is
  non-zero (`sheet_regular`), and `v⁺ ≠ 0` by the jump `8/9` (from the position of the
  sheet, as in `TransitTime`).  No extra hypothesis.

  Part C, the coefficient.  At a sheet point with `v⁻ = c • v⁺` and jump `8/9`:
    * `c² < 1`, `γ = (1 - c)|v⁺|` and `γ² (1 + c) = (8/9)(1 - c)`;
    * with the signed mean `Flow.signedMean` (the projection of `(v⁺ + v⁻)/2` on the
      direction of `v⁺`, no choice involved) `γ · signedMean = 4/9` for EITHER sign of `c`;
    * `γ ≤ 2√2/3 ↔ 0 ≤ c`, `2√2/3 ≤ γ ↔ c ≤ 0`, `2√2/3 < γ ↔ c < 0`;
    * `γ = 2√2/3 ↔ c = 0 ↔ v⁻ = 0`: the value `2√2/3` is taken exactly at a stagnation
      point of the wake-side flow on the sheet.
  `IsBetzFlow.sheet_trichotomy`: on a Betz flow every sheet point is either a wake-side
  stagnation point, or co-directional with `c > 0`, or counter-directional with `c < 0`.

  Part D.  `CounterDirectionalAt F s`: `v⁻ = c • v⁺` with `c < 0`.  With the jump at `s`
  it excludes `CoDirectionalOnSheet F` and gives `γ s > 2√2/3`.

  Part E, the Schmidt–Sparenberg model.  On the sheet the wake-side conjugate velocity is
  `-e^{-π}` times the outer one; hence counter-directional at every point.  With
  `V = ssSpeed (8/9)` the sheet strength is `V (1 + e^{-π}) > 2√2/3`,
  `γ² = (8/9)(1 + e^{-π})/(1 - e^{-π})`, and `γ · (1 - e^{-π})V/2 = 4/9`.

  NOT proved: that a global `Flow` satisfying BADE 2 (`SchmidtSparenbergEdge`, L4) is
  counter-directional near the edge.  `SchmidtSparenbergEdge` concerns only the geometry
  of the sheet; the link between it and the velocities on the sheet is not proved here.
  Nor is the stagnation point of the wake-side flow proved for any flow.  Consequently
  BADE 1 (`BoundedStrength`) for the conjectured flow is NOT obtained from
  `boundedStrength_of_coDirectional`; the counter-directional part needs another bound.
-/
import Mathlib
import BADE.TransitTime
import BADE.SchmidtSparenberg

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### Part A: real algebra -/

/-- `(a + b) · (a - b)/2 = 4/9` from `a² - b² = 8/9` (no sign condition). -/
theorem sum_mul_half_sub_of_betz_jump {a b : ℝ} (hj : a ^ 2 - b ^ 2 = 8 / 9) :
    (a + b) * ((a - b) / 2) = 4 / 9 := by
  linear_combination hj / 2

/-- `a + b ≥ 2√2/3`. -/
theorem sum_ge_of_betz_jump {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : a ^ 2 - b ^ 2 = 8 / 9) :
    2 * Real.sqrt 2 / 3 ≤ a + b := by
  have := sqrt_le_of_sq_sub_sq ha hj
  rw [sqrt_eight_ninths] at this
  linarith

/-- `a + b = 2√2/3 ↔ b = 0`. -/
theorem sum_eq_iff_of_betz_jump {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : a ^ 2 - b ^ 2 = 8 / 9) : a + b = 2 * Real.sqrt 2 / 3 ↔ b = 0 := by
  have h1 := sqrt_le_of_sq_sub_sq ha hj
  rw [sqrt_eight_ninths] at h1
  constructor
  · intro h; linarith
  · intro hb0
    subst hb0
    have : a ^ 2 = 8 / 9 := by linarith
    rw [← sqrt_eight_ninths, ← this, Real.sqrt_sq ha, add_zero]

/-- `(2√2/3)² = 8/9`. -/
theorem two_sqrt_two_div_three_sq : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, mul_pow, h2]; norm_num

theorem two_sqrt_two_div_three_pos : 0 < 2 * Real.sqrt 2 / 3 := by positivity

/-! ### Part B: collinearity on the sheet -/

theorem eucl_pos_of_ne {a : ℝ × ℝ} (ha : a ≠ 0) : 0 < eucl a := by
  rw [eucl]
  apply Real.sqrt_pos.mpr
  by_contra hc
  push Not at hc
  have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  have h2 : a.2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  exact ha (Prod.ext h1 h2)

/-- In the plane, two vectors orthogonal to the same non-zero vector are collinear. -/
theorem exists_smul_of_orthogonal {u w n : ℝ × ℝ} (hn : n ≠ 0) (hu : u ≠ 0)
    (hun : u.1 * n.1 + u.2 * n.2 = 0) (hwn : w.1 * n.1 + w.2 * n.2 = 0) :
    ∃ c : ℝ, w = c • u := by
  have hD1 : n.1 * (u.1 * w.2 - u.2 * w.1) = 0 := by linear_combination w.2 * hun - u.2 * hwn
  have hD2 : n.2 * (u.1 * w.2 - u.2 * w.1) = 0 := by linear_combination u.1 * hwn - w.1 * hun
  have hD : u.1 * w.2 - u.2 * w.1 = 0 := by
    by_contra hc
    apply hn
    exact Prod.ext ((mul_eq_zero.mp hD1).resolve_right hc) ((mul_eq_zero.mp hD2).resolve_right hc)
  have hN : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    have := eucl_pos_of_ne hu
    rw [eucl] at this
    intro h0; rw [h0, Real.sqrt_zero] at this; exact lt_irrefl _ this
  refine ⟨(u.1 * w.1 + u.2 * w.2) / (u.1 ^ 2 + u.2 ^ 2), Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination (-u.2) * hD
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination u.1 * hD

/-- **Collinear one-sided velocities** (any sign of the coefficient). -/
def CollinearOnSheet (F : Flow) : Prop :=
  ∀ s, 0 < s → ∃ c : ℝ, F.velMinus s = c • F.velPlus s

/-- The normal of a regular sheet does not vanish. -/
theorem IsBetzFlow.normal_ne_zero {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s) :
    F.normal s ≠ 0 := by
  intro h0
  apply h.sheet_regular s hs
  have h1 : (deriv F.sheet s).2 = 0 := by
    have := congrArg Prod.fst h0
    simp only [Flow.normal, Prod.fst_zero] at this
    linarith
  have h2 : (deriv F.sheet s).1 = 0 := by
    have := congrArg Prod.snd h0
    simpa [Flow.normal] using this
  exact Prod.ext h2 h1

/-- The jump `8/9` forces `v⁺ ≠ 0`. -/
theorem Flow.velPlus_ne_zero_of_jump (F : Flow) {s : ℝ}
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) : F.velPlus s ≠ 0 := by
  intro h0
  rw [h0, show eucl (0 : ℝ × ℝ) = 0 by simp [eucl]] at hj
  nlinarith [sq_nonneg (eucl (F.velMinus s))]

/-- **Collinearity is proved** for a Betz flow with the position of the sheet. -/
theorem IsBetzFlow.collinearOnSheet {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    CollinearOnSheet F := fun s hs =>
  exists_smul_of_orthogonal (h.normal_ne_zero hs)
    (F.velPlus_ne_zero_of_jump
      (h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs)))
    (h.sheet_tangentPlus s hs) (h.sheet_tangentMinus s hs)

/-! ### Part C: the coefficient `c` -/

/-- **Signed mean velocity on the sheet**: the component of `(v⁺ + v⁻)/2` along the
direction of `v⁺` (zero if `v⁺ = 0`).  For `v⁻ = c • v⁺` it is `(1 + c)|v⁺|/2`. -/
def Flow.signedMean (F : Flow) (s : ℝ) : ℝ :=
  ((F.velPlus s + F.velMinus s).1 * (F.velPlus s).1 +
      (F.velPlus s + F.velMinus s).2 * (F.velPlus s).2) / (2 * eucl (F.velPlus s))

section Coefficient

variable (F : Flow) {s c : ℝ}

/-- The jump in terms of `c`: `|v⁺|² (1 - c²) = 8/9`. -/
theorem Flow.jump_coeff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    eucl (F.velPlus s) ^ 2 * (1 - c ^ 2) = 8 / 9 := by
  rw [hpar, eucl_smul, mul_pow, sq_abs] at hj
  linear_combination hj

/-- `c² < 1`. -/
theorem Flow.coeff_sq_lt_one (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) : c ^ 2 < 1 := by
  have h := F.jump_coeff hpar hj
  by_contra hc
  push Not at hc
  have : eucl (F.velPlus s) ^ 2 * (1 - c ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  linarith

theorem Flow.coeff_bounds (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) : -1 < c ∧ c < 1 := by
  have := F.coeff_sq_lt_one hpar hj
  constructor <;> nlinarith

/-- `γ = (1 - c)|v⁺|`, for either sign of `c`. -/
theorem Flow.gamma_eq_coeff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.gamma s = (1 - c) * eucl (F.velPlus s) := by
  have hc := F.coeff_bounds hpar hj
  have hd : F.velPlus s - F.velMinus s = (1 - c) • F.velPlus s := by
    rw [hpar, sub_smul, one_smul]
  rw [Flow.gamma, hd, eucl_smul, abs_of_pos (by linarith)]

/-- `γ² (1 + c) = (8/9)(1 - c)`, i.e. `γ² = (8/9)(1 - c)/(1 + c)`. -/
theorem Flow.gamma_sq_coeff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.gamma s ^ 2 * (1 + c) = 8 / 9 * (1 - c) := by
  rw [F.gamma_eq_coeff hpar hj]
  linear_combination (1 - c) * F.jump_coeff hpar hj

/-- The signed mean equals `(1 + c)|v⁺|/2`. -/
theorem Flow.signedMean_eq_coeff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.signedMean s = (1 + c) * eucl (F.velPlus s) / 2 := by
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  have hsq := eucl_sq (F.velPlus s)
  rw [Flow.signedMean, hpar]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  linear_combination (-(1 + c)) * hsq

/-- **`γ · signedMean = 4/9` for either orientation.** -/
theorem Flow.gamma_mul_signedMean (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.gamma s * F.signedMean s = 4 / 9 := by
  rw [F.gamma_eq_coeff hpar hj, F.signedMean_eq_coeff hpar hj]
  linear_combination F.jump_coeff hpar hj / 2

/-- **Co-direction ↔ `γ ≤ 2√2/3`.** -/
theorem Flow.gamma_le_iff_coeff_nonneg (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.gamma s ≤ 2 * Real.sqrt 2 / 3 ↔ 0 ≤ c := by
  have hsq := F.gamma_sq_coeff hpar hj
  have hc := F.coeff_bounds hpar hj
  have hg : 0 ≤ F.gamma s := eucl_nonneg _
  have ht := two_sqrt_two_div_three_sq
  have ht0 := two_sqrt_two_div_three_pos
  constructor
  · intro hle
    by_contra hneg
    push Not at hneg
    have h1 : F.gamma s ^ 2 ≤ 8 / 9 := by nlinarith
    nlinarith
  · intro hc0
    by_contra hgt
    push Not at hgt
    have h1 : 8 / 9 < F.gamma s ^ 2 := by nlinarith
    nlinarith

/-- **Counter-direction ↔ `γ > 2√2/3`.** -/
theorem Flow.gamma_gt_iff_coeff_neg (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    2 * Real.sqrt 2 / 3 < F.gamma s ↔ c < 0 := by
  rw [← not_le, ← not_le, F.gamma_le_iff_coeff_nonneg hpar hj]

/-- `2√2/3 ≤ γ ↔ c ≤ 0`. -/
theorem Flow.gamma_ge_iff_coeff_nonpos (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    2 * Real.sqrt 2 / 3 ≤ F.gamma s ↔ c ≤ 0 := by
  have hsq := F.gamma_sq_coeff hpar hj
  have hc := F.coeff_bounds hpar hj
  have hg : 0 ≤ F.gamma s := eucl_nonneg _
  have ht := two_sqrt_two_div_three_sq
  have ht0 := two_sqrt_two_div_three_pos
  constructor
  · intro hle
    by_contra hpos
    push Not at hpos
    have h1 : 8 / 9 ≤ F.gamma s ^ 2 := by nlinarith
    nlinarith
  · intro hc0
    by_contra hlt
    push Not at hlt
    have h1 : F.gamma s ^ 2 < 8 / 9 := by nlinarith
    nlinarith

/-- `c = 0 ↔ v⁻ = 0` (given `v⁺ ≠ 0`, which the jump provides). -/
theorem Flow.coeff_eq_zero_iff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    c = 0 ↔ F.velMinus s = 0 := by
  rw [hpar, smul_eq_zero]
  have := F.velPlus_ne_zero_of_jump hj
  tauto

/-- **The value `2√2/3` is taken exactly at a wake-side stagnation point:**
`γ = 2√2/3 ↔ c = 0 ↔ v⁻ = 0`. -/
theorem Flow.gamma_eq_iff_stagnation (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    (F.gamma s = 2 * Real.sqrt 2 / 3 ↔ c = 0) ∧ (c = 0 ↔ F.velMinus s = 0) := by
  refine ⟨?_, F.coeff_eq_zero_iff hpar hj⟩
  rw [le_antisymm_iff, F.gamma_le_iff_coeff_nonneg hpar hj,
    F.gamma_ge_iff_coeff_nonpos hpar hj]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

end Coefficient

/-- **Trichotomy on the sheet of a Betz flow.**  At every `s > 0` exactly one of:
a wake-side stagnation point (`v⁻ = 0`, `γ = 2√2/3`); co-direction (`c > 0`,
`γ < 2√2/3`); counter-direction (`c < 0`, `γ > 2√2/3`). -/
theorem IsBetzFlow.sheet_trichotomy {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s : ℝ} (hs : 0 < s) :
    (F.velMinus s = 0 ∧ F.gamma s = 2 * Real.sqrt 2 / 3) ∨
      (∃ c : ℝ, 0 < c ∧ F.velMinus s = c • F.velPlus s ∧ F.gamma s < 2 * Real.sqrt 2 / 3) ∨
      (∃ c : ℝ, c < 0 ∧ F.velMinus s = c • F.velPlus s ∧ 2 * Real.sqrt 2 / 3 < F.gamma s) := by
  have hj := h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs)
  obtain ⟨c, hpar⟩ := h.collinearOnSheet outer_side wake_side s hs
  have hst := F.gamma_eq_iff_stagnation hpar hj
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact Or.inr (Or.inr ⟨c, hc, hpar, (F.gamma_gt_iff_coeff_neg hpar hj).mpr hc⟩)
  · exact Or.inl ⟨hst.2.mp hc, hst.1.mpr hc⟩
  · refine Or.inr (Or.inl ⟨c, hc, hpar, lt_of_le_of_ne
      ((F.gamma_le_iff_coeff_nonneg hpar hj).mpr hc.le) fun he => ?_⟩)
    have := hst.1.mp he
    linarith

/-! ### Part D: counter-direction excludes co-direction -/

/-- **Counter-directional one-sided velocities at `s`.** -/
def CounterDirectionalAt (F : Flow) (s : ℝ) : Prop :=
  ∃ c : ℝ, c < 0 ∧ F.velMinus s = c • F.velPlus s

/-- The coefficient is unique when `v⁺ ≠ 0`. -/
theorem coeff_unique {u w : ℝ × ℝ} {c c' : ℝ} (hu : u ≠ 0) (h : w = c • u) (h' : w = c' • u) :
    c = c' := by
  have : (c - c') • u = 0 := by rw [sub_smul, ← h, ← h', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hu)

/-- **Counter-direction at one point refutes `CoDirectionalOnSheet`** and gives
`γ > 2√2/3` there.  Only the jump at `s` is used. -/
theorem Flow.not_coDirectional_of_counterDirectionalAt (F : Flow) {s : ℝ} (hs : 0 < s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (hcd : CounterDirectionalAt F s) :
    ¬ CoDirectionalOnSheet F ∧ 2 * Real.sqrt 2 / 3 < F.gamma s := by
  obtain ⟨c, hc, hpar⟩ := hcd
  refine ⟨fun hco => ?_, (F.gamma_gt_iff_coeff_neg hpar hj).mpr hc⟩
  obtain ⟨c', hc', hpar'⟩ := hco s hs
  have := coeff_unique (F.velPlus_ne_zero_of_jump hj) hpar hpar'
  linarith

/-- The same for a Betz flow with the position of the sheet. -/
theorem IsBetzFlow.not_coDirectional_of_counterDirectionalAt {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s : ℝ} (hs : 0 < s) (hcd : CounterDirectionalAt F s) :
    ¬ CoDirectionalOnSheet F ∧ 2 * Real.sqrt 2 / 3 < F.gamma s :=
  F.not_coDirectional_of_counterDirectionalAt hs
    (h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs)) hcd

/-! ### Part E: the Schmidt–Sparenberg model -/

/-- **On the sheet the wake-side conjugate velocity is `-e^{-π}` times the outer one.**
A real factor multiplies `u - i v` and `(u, v)` alike, so this is counter-direction
with coefficient `c = -e^{-π} ∈ (-1, 0)`. -/
theorem ss_wake_eq_neg_exp_mul (V ξ : ℝ) :
    ssVel V (sheet ξ + 2 * Real.pi * Complex.I) = -(Real.exp (-Real.pi) : ℝ) * ssVel V (sheet ξ) :=
  ssVel_add_two_pi V (sheet ξ)

/-- Counter-direction at every point of the Schmidt–Sparenberg sheet, with one coefficient
`c = -e^{-π}`, `-1 < c < 0`. -/
theorem ss_counterDirectional (V : ℝ) :
    ∃ c : ℝ, c < 0 ∧ -1 < c ∧
      ∀ ξ : ℝ, ssVel V (sheet ξ + 2 * Real.pi * Complex.I) = (c : ℂ) * ssVel V (sheet ξ) := by
  refine ⟨-Real.exp (-Real.pi), by linarith [Real.exp_pos (-Real.pi)], ?_, fun ξ => ?_⟩
  · have : Real.exp (-Real.pi) < 1 := by
      simpa using Real.exp_lt_exp.mpr (show -Real.pi < 0 by linarith [Real.pi_pos])
    linarith
  · rw [ss_wake_eq_neg_exp_mul]; push_cast; ring

theorem exp_neg_pi_sq : Real.exp (-Real.pi) ^ 2 = Real.exp (-(2 * Real.pi)) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_neg_pi_lt_one : Real.exp (-Real.pi) < 1 := by
  simpa using Real.exp_lt_exp.mpr (show -Real.pi < 0 by linarith [Real.pi_pos])

/-- **Sheet strength of the Schmidt–Sparenberg model with the Betz jump**, `V = ssSpeed (8/9)`:
`γ = V (1 + e^{-π})`, strictly larger than `2√2/3`. -/
theorem ss_sheet_strength_betz (ξ : ℝ) :
    ‖ssVel (ssSpeed (8 / 9)) (sheet ξ) - ssVel (ssSpeed (8 / 9)) (sheet ξ + 2 * Real.pi * Complex.I)‖
        = ssSpeed (8 / 9) * (1 + Real.exp (-Real.pi)) ∧
      2 * Real.sqrt 2 / 3 < ssSpeed (8 / 9) * (1 + Real.exp (-Real.pi)) := by
  set V := ssSpeed (8 / 9) with hV
  have hV0 : 0 ≤ V := ssSpeed_nonneg _
  refine ⟨by rw [sheet_strength hV0]; ring, ?_⟩
  have hj : V ^ 2 - (Real.exp (-Real.pi) * V) ^ 2 = 8 / 9 := by
    have := bernoulli_jump (lam2 := 8 / 9) (by norm_num) ξ
    rwa [speed_outer hV0, speed_wake hV0] at this
  have hb : 0 ≤ Real.exp (-Real.pi) * V := by positivity
  have hge := sum_ge_of_betz_jump hV0 hb hj
  have hne : Real.exp (-Real.pi) * V ≠ 0 := by
    have hVpos : V ≠ 0 := by
      intro h0; rw [h0] at hj; norm_num at hj
    exact mul_ne_zero (Real.exp_pos _).ne' hVpos
  have hne' := mt (sum_eq_iff_of_betz_jump hV0 hb hj).mp hne
  have : V + Real.exp (-Real.pi) * V = V * (1 + Real.exp (-Real.pi)) := by ring
  rw [this] at hge hne'
  exact lt_of_le_of_ne hge (Ne.symm hne')

/-- **Closed form:** `γ² = (8/9)(1 + e^{-π})/(1 - e^{-π})`. -/
theorem ss_sheet_strength_sq :
    (ssSpeed (8 / 9) * (1 + Real.exp (-Real.pi))) ^ 2
      = 8 / 9 * (1 + Real.exp (-Real.pi)) / (1 - Real.exp (-Real.pi)) := by
  have hV := ssSpeed_sq (show (0 : ℝ) ≤ 8 / 9 by norm_num)
  rw [← exp_neg_pi_sq] at hV
  have h1 : 0 < 1 - Real.exp (-Real.pi) := by linarith [exp_neg_pi_lt_one]
  have h2 : 0 < 1 - Real.exp (-Real.pi) ^ 2 := by
    have := Real.exp_pos (-Real.pi); nlinarith [exp_neg_pi_lt_one]
  rw [mul_pow, hV]
  field_simp
  ring

/-- **Strength times signed mean in the model:** with `c = -e^{-π}` the signed mean is
`(1 - e^{-π}) V/2` and `γ · signedMean = 4/9`. -/
theorem ss_strength_mul_signedMean :
    (ssSpeed (8 / 9) * (1 + Real.exp (-Real.pi))) *
      ((1 - Real.exp (-Real.pi)) * ssSpeed (8 / 9) / 2) = 4 / 9 := by
  have hV := ssSpeed_sq (show (0 : ℝ) ≤ 8 / 9 by norm_num)
  rw [← exp_neg_pi_sq] at hV
  have h2 : 1 - Real.exp (-Real.pi) ^ 2 ≠ 0 := by
    have := Real.exp_pos (-Real.pi); nlinarith [exp_neg_pi_lt_one]
  have : ssSpeed (8 / 9) ^ 2 * (1 - Real.exp (-Real.pi) ^ 2) = 8 / 9 := by
    rw [hV]; field_simp
  linear_combination this / 2

end

end BADE
