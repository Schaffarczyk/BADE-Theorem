/-
  BADE, part T6 – rigidity of the logarithmic-spiral sheet
  ========================================================

  `SelfSimilar.lean` shows that the Schmidt–Sparenberg spiral is the only
  *self-similar* edge state.  Here self-similarity is not assumed at all:

  * `spiral_rigidity`
      Let the sheet be a logarithmic spiral `θ = s ln ρ`, `s ≠ 0`, and let the
      conjugate velocity be holomorphic between the two sides of the sheet and
      continuous up to them.  If the flow is tangent to the sheet on both sides
      and the squared speeds on the two sides differ by a constant `λ² > 0`,
      then `s = -1` and the flow is `C ζ^{-1/2 + i/2}` – the Schmidt–Sparenberg
      spiral.  No self-similarity (continuous or discrete), no bound on the
      velocity and no growth condition is assumed.

  * `strip_rigidity`  the same statement in the strip coordinate `z = L/(1+is)`.

  Idea of the proof.  In the coordinate `z` the fluid is the strip
  `0 < Im z < h`, `h = 2π/(1+s²)`, and `W = dw/dz` is real on both boundary lines
  (tangency).  The Bernoulli condition reads `W(x)² - W(x+b)² = c e^{2x}` with
  `b = a + i h`.  With the reflected function `R(z) = conj W(conj z + b)` this
  is an identity between holomorphic functions on the real axis, hence in the
  whole strip (`bernoulli_in_strip`, by boundary uniqueness).  On the upper line
  it forces `sin 2h = 0`.  Then `P = W² - A e^{2z}` satisfies
  `P(z) = conj P(conj z + b)`, so `P` is `2a`-periodic and real on both lines,
  hence a real constant `p` (`periodic_real_boundary_const`).  Positivity of
  `W²` on the two lines gives `A > 0`, `e^{2ih} = 1` (so `h = π`, `s² = 1`) and
  `a < 0` (so `s = -1`); a zero of `A e^{2z} + p` inside the strip gives `p = 0`.
  So `W = K e^{z}`.

  What remains open in T6: that the sheet of the global flow is a logarithmic
  spiral near the edge (here it is assumed to be one exactly), and that the
  local, scale-free problem describes the edge of the global flow.
-/
import Mathlib
import BADE.StripLemmas
import BADE.SelfSimilar

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace BADE

noncomputable section

/-! ### The problem in the strip coordinate `z = L / (1 + i s)`

`W = dw/dz` is holomorphic in `0 < Im z < h`, real on both boundary lines
(tangency), and `W(x)² - W(x + b)² = c e^{2x}` with `b = a + i h` (Bernoulli). -/

section core

variable {W : ℂ → ℂ} {h a c : ℝ}

/-- The reflection `z ↦ conj z + a + i h` maps the closed strip to itself. -/
theorem refl_mem_closed {z : ℂ} (hz : z ∈ hStripClosed h) :
    conj z + (a + h * I) ∈ hStripClosed h := by
  have e : (conj z + ((a : ℂ) + h * I)).im = h - z.im := by simp; ring
  exact ⟨by rw [e]; linarith [hz.2], by rw [e]; linarith [hz.1]⟩

theorem refl_mem_open {z : ℂ} (hz : z ∈ hStrip h) : conj z + (a + h * I) ∈ hStrip h := by
  have e : (conj z + ((a : ℂ) + h * I)).im = h - z.im := by simp; ring
  exact ⟨by rw [e]; linarith [hz.2], by rw [e]; linarith [hz.1]⟩

/-- The reflected function `R(z) = conj (W (conj z + b))`. -/
def reflW (W : ℂ → ℂ) (h a : ℝ) (z : ℂ) : ℂ := conj (W (conj z + (a + h * I)))

theorem differentiableOn_reflW (hd : DifferentiableOn ℂ W (hStrip h)) :
    DifferentiableOn ℂ (reflW W h a) (hStrip h) := by
  intro z hz
  have hmem := refl_mem_open (a := a) hz
  have h1 : DifferentiableAt ℂ W (conj z + (a + h * I)) :=
    (hd _ hmem).differentiableAt ((isOpen_hStrip h).mem_nhds hmem)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => W (w + (a + h * I))) (conj z) := by
    have hadd : DifferentiableAt ℂ (fun w : ℂ => w + ((a : ℂ) + h * I)) (conj z) := by fun_prop
    exact DifferentiableAt.comp (conj z) h1 hadd
  have h3 := differentiableAt_conj_conj_iff.mpr h2
  exact h3.differentiableWithinAt

theorem continuousOn_reflW (hc : ContinuousOn W (hStripClosed h)) :
    ContinuousOn (reflW W h a) (hStripClosed h) := by
  have h1 : Continuous fun z : ℂ => conj z + ((a : ℂ) + h * I) := by fun_prop
  have h2 : ContinuousOn (fun z : ℂ => W (conj z + ((a : ℂ) + h * I))) (hStripClosed h) :=
    hc.comp h1.continuousOn fun z hz => refl_mem_closed hz
  exact Complex.continuous_conj.comp_continuousOn h2

/-- **The Bernoulli relation holds in the whole closed strip** (in reflected
form), not only on the real axis. -/
theorem bernoulli_in_strip (hh : 0 < h) (hd : DifferentiableOn ℂ W (hStrip h))
    (hc : ContinuousOn W (hStripClosed h))
    (hrh : ∀ x : ℝ, (W (x + h * I)).im = 0)
    (hB : ∀ x : ℝ, W x ^ 2 - W (x + (a + h * I)) ^ 2 = c * cexp (2 * x)) :
    ∀ z ∈ hStripClosed h, W z ^ 2 - reflW W h a z ^ 2 = c * cexp (2 * z) := by
  set D : ℂ → ℂ := fun z => W z ^ 2 - reflW W h a z ^ 2 - c * cexp (2 * z) with hD
  have hDd : DifferentiableOn ℂ D (hStrip h) := by
    have e1 : DifferentiableOn ℂ (fun z : ℂ => (c : ℂ) * cexp (2 * z)) (hStrip h) := by
      intro z _
      have : DifferentiableAt ℂ (fun z : ℂ => (c : ℂ) * cexp (2 * z)) z := by fun_prop
      exact this.differentiableWithinAt
    exact ((hd.pow 2).sub ((differentiableOn_reflW hd).pow 2)).sub e1
  have hDc : ContinuousOn D (hStripClosed h) := by
    have e1 : Continuous fun z : ℂ => (c : ℂ) * cexp (2 * z) := by fun_prop
    exact ((hc.pow 2).sub ((continuousOn_reflW hc).pow 2)).sub e1.continuousOn
  have hD0 : ∀ x : ℝ, D x = 0 := by
    intro x
    have hreal : (W ((x : ℂ) + (a + h * I))).im = 0 := by
      have := hrh (x + a)
      have e : ((x + a : ℝ) : ℂ) + h * I = (x : ℂ) + (a + h * I) := by push_cast; ring
      rwa [e] at this
    have hR : reflW W h a x = W ((x : ℂ) + (a + h * I)) := by
      simp only [reflW, Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.mpr hreal
    simp only [hD, hR]
    rw [hB x, sub_self]
  have hzero := eq_zero_of_zero_on_bottom hh hDd
    (hDc.mono fun z hz => ⟨hz.1, hz.2.le⟩) hD0
  have hsub : hStripClosed h ⊆ closure (hStrip h) := by rw [closure_hStrip hh]
  have hall : (hStripClosed h).EqOn D (fun _ => (0 : ℂ)) :=
    Set.EqOn.of_subset_closure (fun z hz => hzero z hz) hDc continuousOn_const
      (hStrip_subset_closed h) hsub
  intro z hz
  have := hall hz
  simp only [hD] at this
  exact sub_eq_zero.mp this

/-- **Rigidity in the strip.**  Let `0 < h < 2π`, `a ≠ 0`, `c > 0`.  If `W` is
holomorphic in the strip `0 < Im z < h`, continuous on the closed strip, real on
both boundary lines, and `W(x)² - W(x + a + i h)² = c e^{2x}` for real `x`,
then `h = π`, `a < 0` and `W = K e^{z}` with a real constant `K`,
`K² = c / (1 - e^{2a})`. -/
theorem strip_rigidity (hh0 : 0 < h) (hh2 : h < 2 * Real.pi) (ha : a ≠ 0) (hcpos : 0 < c)
    (hd : DifferentiableOn ℂ W (hStrip h)) (hc : ContinuousOn W (hStripClosed h))
    (hr0 : ∀ x : ℝ, (W x).im = 0) (hrh : ∀ x : ℝ, (W (x + h * I)).im = 0)
    (hB : ∀ x : ℝ, W x ^ 2 - W (x + (a + h * I)) ^ 2 = c * cexp (2 * x)) :
    h = Real.pi ∧ a < 0 ∧ ∃ K : ℝ, K ^ 2 = c / (1 - Real.exp (2 * a)) ∧
      ∀ z ∈ hStripClosed h, W z = K * cexp z := by
  have hstar := bernoulli_in_strip hh0 hd hc hrh hB
  have hsubcl : hStripClosed h ⊆ closure (hStrip h) := by rw [closure_hStrip hh0]
  -- membership helpers
  have hmem0 : ∀ x : ℝ, (x : ℂ) ∈ hStripClosed h := fun x =>
    ⟨by simp, by simpa using hh0.le⟩
  have hmemh : ∀ x : ℝ, (x : ℂ) + h * I ∈ hStripClosed h := fun x =>
    ⟨by simpa using hh0.le, by simp⟩
  -- real numbers on the two lines
  have hW0 : ∀ x : ℝ, W x = ((W x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simpa using hr0 x)
  have hWh : ∀ x : ℝ, W (x + h * I) = ((W (x + h * I)).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simpa using hrh x)
  -- Step 1: sin (2h) = 0
  have hsin : Real.sin (2 * h) = 0 := by
    have e := hstar _ (hmemh 0)
    have hR : reflW W h a ((0 : ℝ) + h * I) = W (a : ℂ) := by
      simp only [reflW]
      have : conj (((0 : ℝ) : ℂ) + (h : ℂ) * I) + ((a : ℂ) + h * I) = (a : ℂ) := by
        simp
      rw [this]
      exact Complex.conj_eq_iff_im.mpr (hr0 a)
    rw [hR, hWh 0, hW0 a] at e
    have him := congrArg Complex.im e
    have hl : ((((W ((0 : ℝ) + h * I)).re : ℂ)) ^ 2 - (((W (a : ℂ)).re : ℂ)) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
      exact Complex.ofReal_im _
    rw [hl] at him
    have hr : ((c : ℂ) * cexp (2 * (((0 : ℝ) : ℂ) + (h : ℂ) * I))).im = c * Real.sin (2 * h) := by
      have : (2 : ℂ) * (((0 : ℝ) : ℂ) + (h : ℂ) * I) = ((2 * h : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    rw [hr] at him
    rcases mul_eq_zero.mp him.symm with h1 | h1
    · exact absurd h1 hcpos.ne'
    · exact h1
  set σ : ℝ := Real.cos (2 * h) with hσ
  have hσ2 : σ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * h)
    rw [hsin] at this
    nlinarith
  have hσcases : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  have hE2 : cexp (((2 * h : ℝ) : ℂ) * I) = (σ : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
    simp [hσ]
  have hE2' : cexp (-(((2 * h : ℝ) : ℂ) * I)) = (σ : ℂ) := by
    rw [Complex.exp_neg, hE2]
    rcases hσcases with h1 | h1 <;> rw [h1] <;> norm_num
  -- Step 2: the constant A
  set e2a : ℝ := Real.exp (2 * a) with he2a
  have he2apos : 0 < e2a := Real.exp_pos _
  have hden : 1 - σ * e2a ≠ 0 := by
    rcases hσcases with h1 | h1
    · rw [h1, one_mul]
      intro h2
      have : e2a = 1 := by linarith
      have := (Real.exp_eq_one_iff _).mp this
      exact ha (by linarith)
    · rw [h1]
      intro h2
      linarith
  set A : ℝ := c / (1 - σ * e2a) with hAdef
  have hA : A * (1 - σ * e2a) = c := div_mul_cancel₀ c hden
  have hA0 : A ≠ 0 := by
    intro h1
    rw [h1, zero_mul] at hA
    exact hcpos.ne' hA.symm
  have hA' : (A : ℂ) * (1 - (σ : ℂ) * (e2a : ℂ)) = (c : ℂ) := by exact_mod_cast hA
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
  -- Step 3: P = W² - A e^{2z} is periodic and real on the boundary
  set P : ℂ → ℂ := fun z => W z ^ 2 - A * cexp (2 * z) with hP
  have hexpd : Differentiable ℂ fun z : ℂ => (A : ℂ) * cexp (2 * z) := by fun_prop
  have hPd : DifferentiableOn ℂ P (hStrip h) := (hd.pow 2).sub hexpd.differentiableOn
  have hPc : ContinuousOn P (hStripClosed h) := (hc.pow 2).sub hexpd.continuous.continuousOn
  have hPsym : ∀ z ∈ hStripClosed h, P z = conj (P (conj z + (a + h * I))) := by
    intro z hz
    have hconjexp : conj (cexp (2 * (conj z + ((a : ℂ) + h * I))))
        = cexp (2 * z) * (e2a : ℂ) * (σ : ℂ) := by
      rw [← Complex.exp_conj]
      have : conj (2 * (conj z + ((a : ℂ) + h * I)))
          = 2 * z + ((2 * a : ℝ) : ℂ) + -(((2 * h : ℝ) : ℂ) * I) := by
        simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat]
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_add, hE2', ← Complex.ofReal_exp]
    have hRz : conj (W (conj z + ((a : ℂ) + h * I))) = reflW W h a z := rfl
    simp only [hP, map_sub, map_mul, map_pow, Complex.conj_ofReal]
    rw [hconjexp, hRz]
    linear_combination (hstar z hz) - cexp (2 * z) * hA'
  have hper : ∀ z ∈ hStripClosed h, P (z + ((2 * a : ℝ) : ℂ)) = P z := by
    intro z hz
    have h1 := hPsym z hz
    have h2 := hPsym _ (refl_mem_closed (a := a) hz)
    have e : conj (conj z + ((a : ℂ) + h * I)) + ((a : ℂ) + h * I) = z + ((2 * a : ℝ) : ℂ) := by
      simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [e] at h2
    rw [h1, h2, Complex.conj_conj]
  have hexpreal : ∀ x : ℝ, cexp (2 * (x : ℂ)) = ((Real.exp (2 * x) : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_exp]; push_cast; rfl
  have hexptop : ∀ x : ℝ, cexp (2 * ((x : ℂ) + h * I)) = ((Real.exp (2 * x) * σ : ℝ) : ℂ) := by
    intro x
    have : (2 : ℂ) * ((x : ℂ) + h * I) = 2 * (x : ℂ) + ((2 * h : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_add, hE2, hexpreal]
    push_cast; ring
  have hP0 : ∀ z : ℂ, z.im = 0 → (P z).im = 0 := by
    intro z hz
    have hzx : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hz)
    rw [hzx]
    simp only [hP]
    rw [hW0 z.re, hexpreal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.ofReal_im _
  have hPh : ∀ z : ℂ, z.im = h → (P z).im = 0 := by
    intro z hz
    have hzx : z = ((z.re : ℝ) : ℂ) + h * I := Complex.ext (by simp) (by simpa using hz)
    rw [hzx]
    simp only [hP]
    rw [hWh z.re, hexptop, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.ofReal_im _
  obtain ⟨p, hp⟩ := periodic_real_boundary_const hh0 (T := 2 * a) (by
    intro h1; exact ha (by linarith)) hPd hPc hper hP0 hPh
  have hW2 : ∀ z ∈ hStripClosed h, W z ^ 2 = A * cexp (2 * z) + p := by
    intro z hz
    have := hp z hz
    simp only [hP] at this
    linear_combination this
  -- Step 4: signs
  have key0 : ∀ t : ℝ, 0 < t → 0 ≤ A * t + p := by
    intro t ht
    have e := hW2 _ (hmem0 (Real.log t / 2))
    rw [hW0, hexpreal] at e
    have ht' : Real.exp (2 * (Real.log t / 2)) = t := by
      rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log ht]
    rw [ht'] at e
    have e' : (W ((Real.log t / 2 : ℝ) : ℂ)).re ^ 2 = A * t + p := by exact_mod_cast e
    rw [← e']
    positivity
  have keyh : ∀ t : ℝ, 0 < t → 0 ≤ A * (t * σ) + p := by
    intro t ht
    have e := hW2 _ (hmemh (Real.log t / 2))
    rw [hWh, hexptop] at e
    have ht' : Real.exp (2 * (Real.log t / 2)) = t := by
      rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log ht]
    rw [ht'] at e
    have e' : (W (((Real.log t / 2 : ℝ) : ℂ) + h * I)).re ^ 2 = A * (t * σ) + p := by
      exact_mod_cast e
    rw [← e']
    positivity
  have hp0 : 0 ≤ p := by
    by_contra hneg
    rw [not_le] at hneg
    rcases le_or_gt A 0 with hA1 | hA1
    · have := key0 1 one_pos
      linarith
    · have ht : 0 < -p / (2 * A) := div_pos (by linarith) (by linarith)
      have := key0 _ ht
      have e : A * (-p / (2 * A)) = -p / 2 := by field_simp
      rw [e] at this
      linarith
  have hApos : 0 < A := by
    by_contra hneg
    rw [not_lt] at hneg
    have hAneg : A < 0 := lt_of_le_of_ne hneg hA0
    have ht : 0 < (p + 1) / (-A) := by
      apply div_pos <;> linarith
    have := key0 _ ht
    have e : A * ((p + 1) / (-A)) = -(p + 1) := by field_simp
    rw [e] at this
    linarith
  have hσ1 : σ = 1 := by
    rcases hσcases with h1 | h1
    · exact h1
    · exfalso
      have ht : 0 < (p + 1) / A := by positivity
      have := keyh _ ht
      rw [h1] at this
      have e : A * ((p + 1) / A * -1) = -(p + 1) := by field_simp
      rw [e] at this
      linarith
  have hhpi : h = Real.pi := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hσ1
    have hπ := Real.pi_pos
    have hnh : (n : ℝ) * Real.pi = h := by linarith
    have h1 : (0 : ℝ) < n := by
      by_contra hcon
      rw [not_lt] at hcon
      have : (n : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hπ.le
      linarith
    have h2 : (n : ℝ) < 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have : 2 * Real.pi ≤ (n : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hcon hπ.le
      linarith
    have hn1 : n = 1 := by
      have a1 : (0 : ℤ) < n := by exact_mod_cast h1
      have a2 : n < 2 := by exact_mod_cast h2
      omega
    rw [hn1] at hnh
    simpa using hnh.symm
  have haneg : a < 0 := by
    have h1 : 0 < 1 - e2a := by
      have hA2 := hA
      rw [hσ1, one_mul] at hA2
      by_contra hcon
      rw [not_lt] at hcon
      have : A * (1 - e2a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le hcon
      linarith
    have h2 : e2a < 1 := by linarith
    have h3 : 2 * a < 0 := by
      by_contra hcon
      rw [not_lt] at hcon
      have := Real.one_le_exp hcon
      linarith
    linarith
  -- Step 5: p = 0
  have hpz : p = 0 := by
    by_contra hpne
    have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpne)
    set z₀ : ℂ := ((Real.log (p / A) / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I with hz₀
    have hπ := Real.pi_pos
    have hz₀mem : z₀ ∈ hStrip h := by
      have e : z₀.im = Real.pi / 2 := by simp [hz₀]
      exact ⟨by rw [e]; positivity, by rw [e, hhpi]; linarith⟩
    have hexp0 : cexp (2 * z₀) = -((p / A : ℝ) : ℂ) := by
      have : 2 * z₀ = ((Real.log (p / A) : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
        simp only [hz₀]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
        Real.exp_log (by positivity)]
      ring
    have hWz : W z₀ = 0 := by
      have e := hW2 z₀ (hStrip_subset_closed h hz₀mem)
      rw [hexp0] at e
      have : (A : ℂ) * -((p / A : ℝ) : ℂ) + (p : ℂ) = 0 := by
        push_cast
        field_simp
        ring
      rw [this] at e
      exact pow_eq_zero_iff (two_ne_zero) |>.mp e
    have hWd : HasDerivAt W (deriv W z₀) z₀ :=
      ((hd z₀ hz₀mem).differentiableAt ((isOpen_hStrip h).mem_nhds hz₀mem)).hasDerivAt
    have h1 : HasDerivAt (fun z => W z ^ 2) 0 z₀ := by
      have := hWd.fun_pow 2
      simpa [hWz] using this
    have h2 : HasDerivAt (fun z : ℂ => (A : ℂ) * cexp (2 * z) + p)
        ((A : ℂ) * (cexp (2 * z₀) * (2 * 1))) z₀ :=
      ((((hasDerivAt_id z₀).const_mul (2 : ℂ)).cexp).const_mul (A : ℂ)).add_const (p : ℂ)
    have h3 : (fun z => W z ^ 2) =ᶠ[𝓝 z₀] fun z : ℂ => (A : ℂ) * cexp (2 * z) + p := by
      filter_upwards [(isOpen_hStrip h).mem_nhds hz₀mem] with z hz
      exact hW2 z (hStrip_subset_closed h hz)
    have h4 := (h2.congr_of_eventuallyEq h3).unique h1
    rw [hexp0] at h4
    have h5 : (A : ℂ) * (-((p / A : ℝ) : ℂ) * (2 * 1)) = ((-2 * p : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [h5] at h4
    have : (-2 * p : ℝ) = 0 := by exact_mod_cast h4
    linarith
  -- Step 6: W = K e^z
  have hW2' : ∀ z ∈ hStripClosed h, W z ^ 2 = A * cexp (2 * z) := by
    intro z hz
    rw [hW2 z hz, hpz]; simp
  set Q : ℂ → ℂ := fun z => W z * cexp (-z) with hQ
  have hQ2 : ∀ z ∈ hStripClosed h, Q z ^ 2 = A := by
    intro z hz
    simp only [hQ]
    rw [mul_pow, hW2' z hz, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have : 2 * z + ((2 : ℕ) : ℂ) * -z = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have hQd : DifferentiableOn ℂ Q (hStrip h) := by
    have : Differentiable ℂ fun z : ℂ => cexp (-z) := by fun_prop
    exact hd.mul this.differentiableOn
  have hQc : ContinuousOn Q (hStripClosed h) := by
    have : Continuous fun z : ℂ => cexp (-z) := by fun_prop
    exact hc.mul this.continuousOn
  have hQ'0 : (hStrip h).EqOn (deriv Q) 0 := by
    intro z hz
    have hQz : HasDerivAt Q (deriv Q z) z :=
      ((hQd z hz).differentiableAt ((isOpen_hStrip h).mem_nhds hz)).hasDerivAt
    have h1 := hQz.fun_pow 2
    have h2 : (fun z => Q z ^ 2) =ᶠ[𝓝 z] fun _ => (A : ℂ) := by
      filter_upwards [(isOpen_hStrip h).mem_nhds hz] with w hw
      exact hQ2 w (hStrip_subset_closed h hw)
    have h3 := h1.unique ((hasDerivAt_const z (A : ℂ)).congr_of_eventuallyEq h2)
    have hQne : Q z ≠ 0 := by
      intro h0
      have := hQ2 z (hStrip_subset_closed h hz)
      rw [h0] at this
      simp at this
      exact hAc this.symm
    have h4 : (2 : ℂ) * Q z * deriv Q z = 0 := by simpa using h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (mul_ne_zero two_ne_zero hQne)
    · exact h5
  set c₀ : ℂ := ((h / 2 : ℝ) : ℂ) * I with hc₀
  have hc₀mem : c₀ ∈ hStrip h := by
    have e : c₀.im = h / 2 := by simp [hc₀]
    exact ⟨by rw [e]; linarith, by rw [e]; linarith⟩
  have hQconst : (hStrip h).EqOn Q (fun _ => Q c₀) := fun z hz =>
    (isOpen_hStrip h).is_const_of_deriv_eq_zero (convex_hStrip h).isPreconnected hQd hQ'0 hz hc₀mem
  have hQall : (hStripClosed h).EqOn Q (fun _ => Q c₀) :=
    Set.EqOn.of_subset_closure hQconst hQc continuousOn_const (hStrip_subset_closed h) hsubcl
  have hQ0 : Q c₀ = W 0 := by
    have := hQall (hmem0 0)
    simp only [hQ] at this
    simpa using this.symm
  have hW00 : W 0 = ((W 0).re : ℂ) := by
    have := hW0 0
    simpa using this
  refine ⟨hhpi, haneg, (W 0).re, ?_, ?_⟩
  · have h1 := hQ2 _ (hmem0 0)
    have h2 := hQall (hmem0 0)
    simp only at h2
    rw [h2, hQ0, hW00] at h1
    have h3 : (W 0).re ^ 2 = A := by exact_mod_cast h1
    rw [h3, hAdef, hσ1, one_mul]
  · intro z hz
    have h1 : W z * cexp (-z) = Q c₀ := hQall hz
    rw [hQ0, hW00] at h1
    have h2 : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add]; simp
    calc W z = W z * (cexp (-z) * cexp z) := by rw [h2, mul_one]
      _ = W z * cexp (-z) * cexp z := by ring
      _ = ((W 0).re : ℂ) * cexp z := by rw [h1]

end core

/-! ### Back to the edge problem -/

/-- For a complex number with vanishing imaginary part, `w² = ‖w‖²`. -/
theorem sq_eq_norm_sq_of_im_eq_zero {w : ℂ} (hw : w.im = 0) : w ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hw)
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-- **Rigidity of the logarithmic-spiral sheet.**  Let the sheet be the
logarithmic spiral `θ = s ln ρ` with `s ≠ 0`, and let the conjugate velocity `f`
(in the log-coordinate `L = ln ζ`) be holomorphic between the two sides of the
sheet and continuous up to them.  If the flow is tangent to the sheet on both
sides (`hT1`, `hT2`) and the squared speeds on the two sides differ by the
constant `λ² > 0` (`hB`), then `s = -1` and `f = C ζ^{-1/2 + i/2}`: the
Schmidt–Sparenberg spiral.

No self-similarity, no bound on the velocity and no growth condition is
assumed. -/
theorem spiral_rigidity {f : ℂ → ℂ} {s lam2 : ℝ} (hs : s ≠ 0) (hlam : 0 < lam2)
    (hf : DifferentiableOn ℂ f (spiralStrip s))
    (hfc : ContinuousOn f (spiralStripClosed s))
    (hT1 : ∀ ξ : ℝ, (f (spiral s ξ) * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hT2 : ∀ ξ : ℝ, (f (spiral s ξ + 2 * Real.pi * I)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hB : ∀ ξ : ℝ, ‖f (spiral s ξ)‖ ^ 2 - ‖f (spiral s ξ + 2 * Real.pi * I)‖ ^ 2 = lam2) :
    s = -1 ∧ ∃ C : ℂ, ∀ L ∈ spiralStripClosed s, f L = plVel C ssExp L := by
  have hπ := Real.pi_pos
  have hs2 : 0 < s ^ 2 := by positivity
  have hq : (0 : ℝ) < 1 + s ^ 2 := by positivity
  set d : ℂ := 1 + s * I with hd
  have hdne : d ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hd] at this
  set h : ℝ := 2 * Real.pi / (1 + s ^ 2) with hh
  set a : ℝ := 2 * Real.pi * s / (1 + s ^ 2) with ha
  have hh1 : h * (1 + s ^ 2) = 2 * Real.pi := div_mul_cancel₀ _ hq.ne'
  have ha1 : a = s * h := by rw [ha, hh]; ring
  have hh0 : 0 < h := by positivity
  have hh2 : h < 2 * Real.pi := by
    rw [hh, div_lt_iff₀ hq]
    nlinarith
  have ha0 : a ≠ 0 := by
    rw [ha1]; exact mul_ne_zero hs hh0.ne'
  -- geometry of the change of variable `L = d z`
  have hgeo : ∀ z : ℂ, (d * z).im - s * (d * z).re = (1 + s ^ 2) * z.im := by
    intro z
    simp [hd, Complex.mul_im, Complex.mul_re]
    ring
  have hmapo : ∀ z ∈ hStrip h, d * z ∈ spiralStrip s := by
    intro z hz
    constructor
    · show 0 < (d * z).im - s * (d * z).re
      rw [hgeo]; exact mul_pos hq hz.1
    · show (d * z).im - s * (d * z).re < 2 * Real.pi
      rw [hgeo, ← hh1]; nlinarith [hz.2]
  have hmapc : ∀ z ∈ hStripClosed h, d * z ∈ spiralStripClosed s := by
    intro z hz
    constructor
    · show 0 ≤ (d * z).im - s * (d * z).re
      rw [hgeo]; exact mul_nonneg hq.le hz.1
    · show (d * z).im - s * (d * z).re ≤ 2 * Real.pi
      rw [hgeo, ← hh1]; nlinarith [hz.2]
  have hdb : d * ((a : ℂ) + h * I) = 2 * Real.pi * I := by
    apply Complex.ext
    · simp [hd, Complex.mul_re, ha1]
    · simp [hd, Complex.mul_im, ha1]
      nlinarith
  have hdx : ∀ x : ℝ, d * (x : ℂ) = spiral s x := fun x => by simp [hd, spiral]
  -- the function `W = dw/dz`
  set W : ℂ → ℂ := fun z => d * f (d * z) * cexp (d * z) with hW
  have hWd : DifferentiableOn ℂ W (hStrip h) := by
    have hmul : Differentiable ℂ fun z : ℂ => d * z := by fun_prop
    have h1 : DifferentiableOn ℂ (fun z => f (d * z)) (hStrip h) :=
      hf.comp hmul.differentiableOn hmapo
    have h2 : Differentiable ℂ fun z : ℂ => cexp (d * z) := by fun_prop
    exact (h1.const_mul d).mul h2.differentiableOn
  have hWc : ContinuousOn W (hStripClosed h) := by
    have hmul : Continuous fun z : ℂ => d * z := by fun_prop
    have h1 : ContinuousOn (fun z => f (d * z)) (hStripClosed h) :=
      hfc.comp hmul.continuousOn hmapc
    have h2 : Continuous fun z : ℂ => cexp (d * z) := by fun_prop
    exact (continuousOn_const.mul h1).mul h2.continuousOn
  have hexp2pi : ∀ w : ℂ, cexp (w + 2 * Real.pi * I) = cexp w := fun w => by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- values of `W` on the two lines
  have hWbot : ∀ x : ℝ, W x = f (spiral s x) * ((1 + s * I) * cexp (spiral s x)) := by
    intro x
    simp only [hW, hdx]
    ring
  have hWtop : ∀ x : ℝ, W ((x : ℂ) + (a + h * I))
      = f (spiral s x + 2 * Real.pi * I) * ((1 + s * I) * cexp (spiral s x)) := by
    intro x
    have : d * ((x : ℂ) + (a + h * I)) = spiral s x + 2 * Real.pi * I := by
      rw [mul_add, hdb, hdx]
    simp only [hW, this, hexp2pi]
    ring
  have hr0 : ∀ x : ℝ, (W x).im = 0 := fun x => by rw [hWbot]; exact hT1 x
  have hrtop : ∀ x : ℝ, (W ((x : ℂ) + (a + h * I))).im = 0 := fun x => by
    rw [hWtop]; exact hT2 x
  have hrh : ∀ x : ℝ, (W (x + h * I)).im = 0 := by
    intro x
    have := hrtop (x - a)
    have e : ((x - a : ℝ) : ℂ) + ((a : ℂ) + h * I) = (x : ℂ) + h * I := by push_cast; ring
    rwa [e] at this
  -- Bernoulli
  have hnd : ‖d‖ ^ 2 = 1 + s ^ 2 := by
    rw [Complex.sq_norm, hd, Complex.normSq_apply]
    simp
    ring
  have hnexp : ∀ x : ℝ, ‖cexp (spiral s x)‖ = Real.exp x := by
    intro x
    rw [Complex.norm_exp]
    simp [spiral]
  have hBW : ∀ x : ℝ, W x ^ 2 - W (x + ((a : ℂ) + h * I)) ^ 2
      = ((lam2 * (1 + s ^ 2) : ℝ) : ℂ) * cexp (2 * x) := by
    intro x
    rw [sq_eq_norm_sq_of_im_eq_zero (hr0 x), sq_eq_norm_sq_of_im_eq_zero (hrtop x),
      hWbot, hWtop]
    have e1 : ‖f (spiral s x) * ((1 + s * I) * cexp (spiral s x))‖ ^ 2
        = ‖f (spiral s x)‖ ^ 2 * ((1 + s ^ 2) * Real.exp x ^ 2) := by
      rw [norm_mul, norm_mul, hnexp, mul_pow, mul_pow, ← hd, hnd]
    have e2 : ‖f (spiral s x + 2 * Real.pi * I) * ((1 + s * I) * cexp (spiral s x))‖ ^ 2
        = ‖f (spiral s x + 2 * Real.pi * I)‖ ^ 2 * ((1 + s ^ 2) * Real.exp x ^ 2) := by
      rw [norm_mul, norm_mul, hnexp, mul_pow, mul_pow, ← hd, hnd]
    rw [e1, e2]
    have e3 : cexp (2 * (x : ℂ)) = ((Real.exp x ^ 2 : ℝ) : ℂ) := by
      rw [← Real.exp_nat_mul, Complex.ofReal_exp]
      push_cast
      rfl
    rw [e3, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    rw [← hB x]
    ring
  obtain ⟨hhpi, haneg, K, -, hK⟩ := strip_rigidity hh0 hh2 ha0 (mul_pos hlam hq)
    hWd hWc hr0 hrh hBW
  -- s = -1
  have hs1 : s = -1 := by
    have h1 : 1 + s ^ 2 = 2 := by
      have := hh1
      rw [hhpi] at this
      nlinarith
    have h2 : s < 0 := by
      rw [ha1] at haneg
      by_contra hcon
      rw [not_lt] at hcon
      have : 0 ≤ s * h := mul_nonneg hcon hh0.le
      linarith
    nlinarith
  refine ⟨hs1, K / d, fun L hL => ?_⟩
  -- the point `z = L / d`
  have hLz : d * (L / d) = L := by field_simp
  have hzmem : L / d ∈ hStripClosed h := by
    have e := hgeo (L / d)
    rw [hLz] at e
    have him : (L / d).im = (L.im - s * L.re) / (1 + s ^ 2) := by
      rw [e]; field_simp
    constructor
    · show 0 ≤ (L / d).im
      rw [him]; exact div_nonneg hL.1 hq.le
    · show (L / d).im ≤ h
      rw [him, hh]
      exact div_le_div_of_nonneg_right hL.2 hq.le
  have hWL := hK (L / d) hzmem
  simp only [hW] at hWL
  rw [hLz] at hWL
  -- solve for `f L`
  have hexpne : cexp L ≠ 0 := Complex.exp_ne_zero L
  have hfL : f L = (K : ℂ) / d * (cexp (L / d) * cexp (-L)) := by
    have h1 : cexp L * cexp (-L) = 1 := by rw [← Complex.exp_add]; simp
    have h2 : d * f L * cexp L * cexp (-L) = (K : ℂ) * cexp (L / d) * cexp (-L) := by
      rw [hWL]
    have h3 : d * f L = (K : ℂ) * cexp (L / d) * cexp (-L) := by
      rw [← h2, mul_assoc (d * f L), h1, mul_one]
    field_simp
    linear_combination h3
  rw [hfL, plVel, ← Complex.exp_add]
  congr 2
  -- exponent: 1/d - 1 = ssExp for s = -1
  have hd1 : d = 1 - I := by rw [hd, hs1]; push_cast; ring
  have hinv : (1 : ℂ) / d = (1 + I) / 2 := by
    rw [hd1, div_eq_div_iff (by rw [← hd1]; exact hdne) two_ne_zero]
    linear_combination (1 : ℂ) * I_sq
  rw [div_eq_mul_one_div L d, hinv, ssExp]
  ring

/-- **The hypotheses of `spiral_rigidity` are satisfiable.**  The
Schmidt–Sparenberg flow `ssVel (ssSpeed λ²)` on the spiral `s = -1` is entire,
tangent to the sheet on both sides and carries the jump `λ²`. -/
theorem ssVel_satisfies_rigidity_hypotheses {lam2 : ℝ} (hlam : 0 ≤ lam2) :
    Differentiable ℂ (ssVel (ssSpeed lam2)) ∧
    (∀ ξ : ℝ, (ssVel (ssSpeed lam2) (spiral (-1) ξ)
        * ((1 + ((-1 : ℝ) : ℂ) * I) * cexp (spiral (-1) ξ))).im = 0) ∧
    (∀ ξ : ℝ, (ssVel (ssSpeed lam2) (spiral (-1) ξ + 2 * Real.pi * I)
        * ((1 + ((-1 : ℝ) : ℂ) * I) * cexp (spiral (-1) ξ))).im = 0) ∧
    (∀ ξ : ℝ, ‖ssVel (ssSpeed lam2) (spiral (-1) ξ)‖ ^ 2
        - ‖ssVel (ssSpeed lam2) (spiral (-1) ξ + 2 * Real.pi * I)‖ ^ 2 = lam2) := by
  have hsp : ∀ ξ : ℝ, spiral (-1) ξ = sheet ξ := by
    intro ξ
    simp only [spiral, sheet]
    push_cast
    ring
  have hd : (1 + ((-1 : ℝ) : ℂ) * I) = 1 - I := by push_cast; ring
  refine ⟨?_, fun ξ => ?_, fun ξ => ?_, fun ξ => ?_⟩
  · unfold ssVel
    fun_prop
  · rw [hsp, hd, tangent_outer]
    exact Complex.ofReal_im _
  · rw [hsp, hd, tangent_wake]
    exact Complex.ofReal_im _
  · rw [hsp]
    exact bernoulli_jump hlam ξ

end

end BADE
