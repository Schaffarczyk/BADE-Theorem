/-
  BoCoScha paper, Theorem 4 (cone non-existence at a transparent edge)
  ====================================================================

  Lean 4 / Mathlib formalisation of the ODE core of the proof.

  Setting of the paper.  A one-homogeneous blow-up limit `v₀ = ρ g(θ)` is
  harmonic iff `g'' + g = 0`.  On a ray where `g = 0` one has
  `|∇v₀|² = g² + g'² = g'²`, so that

  * continuity of `∇v₀` across the passive ray `θp` means that `g` and `g'`
    match there, i.e. `g` solves `g'' + g = 0` on the whole slit circle
    `(θs, θs + 2π)`;
  * the Bernoulli jump across the sheet `θs` reads
    `g'(θs⁺)² − g'((θs + 2π)⁻)² = ± λ_E²`.

  What is proved here (no `sorry`, no extra axioms):

  * `ConeProfile.eq_sin_cos`        general solution on an arc, anchored anywhere
  * `ConeProfile.deriv_periodic`    `g'` has the same value on both faces of the slit
  * `passive_ray_antipodal`         the only interior zero is `θp = θs + π`
  * `cone_nonexistence`             Theorem 4, non-degenerate case
  * `cone_nonexistence_degenerate`  Theorem 4, wake phase degenerate at the edge
  * `theorem4`                      both cases combined

  What is *not* formalised: the reduction from the 2-D free-boundary problem to
  the angular ODE (the two bullet points above), and the final sentence of the
  theorem about minimisers of Eq. (11) (which needs the blow-up theory).
-/
import Mathlib

open Real Set

namespace BADE

/-- Angular profile of a one-homogeneous harmonic function `v₀ = ρ g(θ)` on the
closed arc `[a, b]`: `d` plays the role of `g'`, and `g'' + g = 0` holds in the
open arc.  `g` and `d` are continuous up to the two bounding rays, so `d a`,
`d b` are the one-sided limits of `g'` used in the paper. -/
structure ConeProfile (g d : ℝ → ℝ) (a b : ℝ) : Prop where
  cont_g : ContinuousOn g (Icc a b)
  cont_d : ContinuousOn d (Icc a b)
  deriv_g : ∀ θ ∈ Ioo a b, HasDerivAt g (d θ) θ
  deriv_d : ∀ θ ∈ Ioo a b, HasDerivAt d (-g θ) θ

namespace ConeProfile

variable {g d : ℝ → ℝ} {a b : ℝ}

/-- First invariant: `g sin(θ - c) + g' cos(θ - c)` is constant on the arc. -/
theorem inv_sin (h : ConeProfile g d a b) (c : ℝ) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    g x * sin (x - c) + d x * cos (x - c) = g y * sin (y - c) + d y * cos (y - c) := by
  -- it suffices to treat `x < y`
  have key : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x < y →
      g x * sin (x - c) + d x * cos (x - c) = g y * sin (y - c) + d y * cos (y - c) := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hcont : ContinuousOn (fun θ => g θ * sin (θ - c) + d θ * cos (θ - c)) (Icc x y) := by
      have h1 : ContinuousOn g (Icc x y) := h.cont_g.mono hsub
      have h2 : ContinuousOn d (Icc x y) := h.cont_d.mono hsub
      have h3 : Continuous fun θ : ℝ => sin (θ - c) := by fun_prop
      have h4 : Continuous fun θ : ℝ => cos (θ - c) := by fun_prop
      exact (h1.mul h3.continuousOn).add (h2.mul h4.continuousOn)
    have hder : ∀ t ∈ Ioo x y,
        HasDerivAt (fun θ => g θ * sin (θ - c) + d θ * cos (θ - c)) ((fun _ => (0 : ℝ)) t) t := by
      intro t ht
      have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      have hs : HasDerivAt (fun θ : ℝ => sin (θ - c)) (cos (t - c)) t := by
        simpa using ((hasDerivAt_id' t).sub_const c).sin
      have hc : HasDerivAt (fun θ : ℝ => cos (θ - c)) (-sin (t - c)) t := by
        simpa using ((hasDerivAt_id' t).sub_const c).cos
      have := ((h.deriv_g t ht').mul hs).add ((h.deriv_d t ht').mul hc)
      convert this using 1
      ring
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope _ _ hxy hcont hder
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have := (eq_div_iff hne).mp ht
    simp only [zero_mul] at this
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact key x y hx hy hxy
  · rw [hxy]
  · exact (key y x hy hx hxy).symm

/-- Second invariant: `g cos(θ - c) - g' sin(θ - c)` is constant on the arc. -/
theorem inv_cos (h : ConeProfile g d a b) (c : ℝ) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    g x * cos (x - c) - d x * sin (x - c) = g y * cos (y - c) - d y * sin (y - c) := by
  have key : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x < y →
      g x * cos (x - c) - d x * sin (x - c) = g y * cos (y - c) - d y * sin (y - c) := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hcont : ContinuousOn (fun θ => g θ * cos (θ - c) - d θ * sin (θ - c)) (Icc x y) := by
      have h1 : ContinuousOn g (Icc x y) := h.cont_g.mono hsub
      have h2 : ContinuousOn d (Icc x y) := h.cont_d.mono hsub
      have h3 : Continuous fun θ : ℝ => sin (θ - c) := by fun_prop
      have h4 : Continuous fun θ : ℝ => cos (θ - c) := by fun_prop
      exact (h1.mul h4.continuousOn).sub (h2.mul h3.continuousOn)
    have hder : ∀ t ∈ Ioo x y,
        HasDerivAt (fun θ => g θ * cos (θ - c) - d θ * sin (θ - c)) ((fun _ => (0 : ℝ)) t) t := by
      intro t ht
      have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      have hs : HasDerivAt (fun θ : ℝ => sin (θ - c)) (cos (t - c)) t := by
        simpa using ((hasDerivAt_id' t).sub_const c).sin
      have hc : HasDerivAt (fun θ : ℝ => cos (θ - c)) (-sin (t - c)) t := by
        simpa using ((hasDerivAt_id' t).sub_const c).cos
      have := ((h.deriv_g t ht').mul hc).sub ((h.deriv_d t ht').mul hs)
      convert this using 1
      ring
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope _ _ hxy hcont hder
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have := (eq_div_iff hne).mp ht
    simp only [zero_mul] at this
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact key x y hx hy hxy
  · rw [hxy]
  · exact (key y x hy hx hxy).symm

/-- General solution on the arc, anchored at an arbitrary point `c` of the arc:
`g(θ) = g'(c) sin(θ - c) + g(c) cos(θ - c)`. -/
theorem eq_sin_cos (h : ConeProfile g d a b) {c θ : ℝ}
    (hc : c ∈ Icc a b) (hθ : θ ∈ Icc a b) :
    g θ = d c * sin (θ - c) + g c * cos (θ - c) := by
  have h1 := h.inv_sin c hθ hc
  have h2 := h.inv_cos c hθ hc
  simp only [sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add, sub_zero] at h1 h2
  have hsc := sin_sq_add_cos_sq (θ - c)
  calc g θ = g θ * (sin (θ - c) ^ 2 + cos (θ - c) ^ 2) := by rw [hsc, mul_one]
    _ = (g θ * sin (θ - c) + d θ * cos (θ - c)) * sin (θ - c)
          + (g θ * cos (θ - c) - d θ * sin (θ - c)) * cos (θ - c) := by ring
    _ = d c * sin (θ - c) + g c * cos (θ - c) := by rw [h1, h2]

/-- The matching formula for `g'`. -/
theorem deriv_eq_cos_sin (h : ConeProfile g d a b) {c θ : ℝ}
    (hc : c ∈ Icc a b) (hθ : θ ∈ Icc a b) :
    d θ = d c * cos (θ - c) - g c * sin (θ - c) := by
  have h1 := h.inv_sin c hθ hc
  have h2 := h.inv_cos c hθ hc
  simp only [sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add, sub_zero] at h1 h2
  have hsc := sin_sq_add_cos_sq (θ - c)
  calc d θ = d θ * (sin (θ - c) ^ 2 + cos (θ - c) ^ 2) := by rw [hsc, mul_one]
    _ = (g θ * sin (θ - c) + d θ * cos (θ - c)) * cos (θ - c)
          - (g θ * cos (θ - c) - d θ * sin (θ - c)) * sin (θ - c) := by ring
    _ = d c * cos (θ - c) - g c * sin (θ - c) := by rw [h1, h2]

/-- On the slit circle `(θs, θs + 2π)` the one-sided values of `g'` on the two
faces of the slit coincide ("the two endpoint conditions reduce to one"). -/
theorem deriv_periodic {θs : ℝ} (h : ConeProfile g d θs (θs + 2 * π)) :
    d (θs + 2 * π) = d θs := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have ha : θs ∈ Icc θs (θs + 2 * π) := ⟨le_rfl, by linarith⟩
  have hb : θs + 2 * π ∈ Icc θs (θs + 2 * π) := ⟨by linarith, le_rfl⟩
  have := h.deriv_eq_cos_sin ha hb
  simpa using this

/-- Likewise `g` itself takes the same value on both faces of the slit. -/
theorem periodic {θs : ℝ} (h : ConeProfile g d θs (θs + 2 * π)) :
    g (θs + 2 * π) = g θs := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have ha : θs ∈ Icc θs (θs + 2 * π) := ⟨le_rfl, by linarith⟩
  have hb : θs + 2 * π ∈ Icc θs (θs + 2 * π) := ⟨by linarith, le_rfl⟩
  have := h.eq_sin_cos ha hb
  simpa using this

/-- A profile whose Cauchy data vanish at one point of the arc vanishes on the
whole arc (used for the degenerate case). -/
theorem eq_zero_of_cauchy_zero (h : ConeProfile g d a b) {c : ℝ} (hc : c ∈ Icc a b)
    (hg : g c = 0) (hd : d c = 0) {θ : ℝ} (hθ : θ ∈ Icc a b) : g θ = 0 ∧ d θ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [h.eq_sin_cos hc hθ, hg, hd]; ring
  · rw [h.deriv_eq_cos_sin hc hθ, hg, hd]; ring

end ConeProfile

/-- With `g(θs) = 0` the profile is `g = A sin(θ - θs)`, `A = g'(θs⁺)`. -/
theorem profile_eq_sin {g d : ℝ → ℝ} {θs : ℝ} (h : ConeProfile g d θs (θs + 2 * π))
    (h0 : g θs = 0) {θ : ℝ} (hθ : θ ∈ Icc θs (θs + 2 * π)) :
    g θ = d θs * sin (θ - θs) := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  have ha : θs ∈ Icc θs (θs + 2 * π) := ⟨le_rfl, by linarith⟩
  rw [h.eq_sin_cos ha hθ, h0]; ring

/-- The passive branch is forced to leave the edge antipodally to the sheet:
the only interior zero of a non-trivial profile is `θp = θs + π`. -/
theorem passive_ray_antipodal {g d : ℝ → ℝ} {θs θp : ℝ}
    (h : ConeProfile g d θs (θs + 2 * π)) (h0 : g θs = 0) (hA : d θs ≠ 0)
    (hθp : θp ∈ Ioo θs (θs + 2 * π)) (hp : g θp = 0) : θp = θs + π := by
  have hrep := profile_eq_sin h h0 (Ioo_subset_Icc_self hθp)
  rw [hp] at hrep
  have hsin : sin (θp - θs) = 0 := by
    rcases mul_eq_zero.mp hrep.symm with h1 | h1
    · exact absurd h1 hA
    · exact h1
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpos : (0 : ℝ) < θp - θs := by linarith [hθp.1]
  have hlt : θp - θs < 2 * π := by linarith [hθp.2]
  rw [← hn] at hpos hlt
  have hn0 : (0 : ℝ) < n := by
    by_contra hneg
    rw [not_lt] at hneg
    have : (n : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg pi_pos.le
    linarith
  have hn2 : (n : ℝ) < 2 := by
    by_contra hge
    rw [not_lt] at hge
    have : 2 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hge pi_pos.le
    linarith
  have hn1 : n = 1 := by
    have h1 : (0 : ℤ) < n := by exact_mod_cast hn0
    have h2 : n < (2 : ℤ) := by exact_mod_cast hn2
    omega
  rw [hn1] at hn
  push_cast at hn
  linarith

/-- **Theorem 4, non-degenerate case.**  If `∇v₀` is continuous across the
passive ray, `g` solves `g'' + g = 0` on the whole slit circle
`(θs, θs + 2π)`.  Then `|g'|` takes the same value on both faces of the sheet,
so the jump of `|∇v₀|²` across the sheet cannot equal any `λ_E² > 0`
(in either orientation of the two phases). -/
theorem cone_nonexistence {g d : ℝ → ℝ} {θs lamE2 : ℝ} (hlam : 0 < lamE2)
    (h : ConeProfile g d θs (θs + 2 * π)) :
    |d θs ^ 2 - d (θs + 2 * π) ^ 2| ≠ lamE2 := by
  rw [h.deriv_periodic]
  simp only [sub_self, abs_zero]
  exact hlam.ne

/-- **Theorem 4, degenerate case.**  The wake phase degenerates at the edge
(`v₀ ≡ 0` on one sector); the outer phase occupies the complementary sector
`[a, b]`, bounded by the sheet and the passive branch (in either order).
Continuity of `∇v₀` across the passive branch gives `g = g' = 0` there; then
`g'` also vanishes at the sheet, so the jump (outer value minus `0`) cannot be
`λ_E² > 0`. -/
theorem cone_nonexistence_degenerate {g d : ℝ → ℝ} {a b lamE2 : ℝ} (hab : a ≤ b)
    (hlam : 0 < lamE2) (h : ConeProfile g d a b) :
    -- passive branch at `b`, sheet at `a`
    (g b = 0 → d b = 0 → d a ^ 2 - 0 ≠ lamE2) ∧
    -- passive branch at `a`, sheet at `b`
    (g a = 0 → d a = 0 → d b ^ 2 - 0 ≠ lamE2) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨fun hg hd => ?_, fun hg hd => ?_⟩
  · rw [(h.eq_zero_of_cauchy_zero hb hg hd ha).2]
    simpa using hlam.ne
  · rw [(h.eq_zero_of_cauchy_zero ha hg hd hb).2]
    simpa using hlam.ne

/-- **Theorem 4 (cone non-existence at a transparent edge), ODE form.**
There is no angular profile realising the jump `λ_E² > 0` across the sheet,
neither with two non-degenerate phases nor with a degenerate wake phase. -/
theorem theorem4 (lamE2 : ℝ) (hlam : 0 < lamE2) :
    -- (A) both phases present, `∇v₀` continuous across the passive ray
    (¬ ∃ (g d : ℝ → ℝ) (θs : ℝ), ConeProfile g d θs (θs + 2 * π) ∧
        |d θs ^ 2 - d (θs + 2 * π) ^ 2| = lamE2) ∧
    -- (B) wake phase degenerate; outer phase on the sector `[θs, θp]`
    (¬ ∃ (g d : ℝ → ℝ) (θs θp : ℝ), θs ≤ θp ∧ ConeProfile g d θs θp ∧
        g θp = 0 ∧ d θp = 0 ∧ d θs ^ 2 - 0 = lamE2) ∧
    -- (B') the same with the sector on the other side of the sheet, `[θp, θs]`
    (¬ ∃ (g d : ℝ → ℝ) (θs θp : ℝ), θp ≤ θs ∧ ConeProfile g d θp θs ∧
        g θp = 0 ∧ d θp = 0 ∧ d θs ^ 2 - 0 = lamE2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, d, θs, h, hj⟩
    exact cone_nonexistence hlam h hj
  · rintro ⟨g, d, θs, θp, hle, h, hg, hd, hj⟩
    exact (cone_nonexistence_degenerate hle hlam h).1 hg hd hj
  · rintro ⟨g, d, θs, θp, hle, h, hg, hd, hj⟩
    exact (cone_nonexistence_degenerate hle hlam h).2 hg hd hj

/-- The value used in the paper: `λ_E² = 8/9` (Betz disk, `Δp = 4/9`). -/
theorem theorem4_betz :
    ¬ ∃ (g d : ℝ → ℝ) (θs : ℝ), ConeProfile g d θs (θs + 2 * π) ∧
        |d θs ^ 2 - d (θs + 2 * π) ^ 2| = 8 / 9 :=
  (theorem4 (8 / 9) (by norm_num)).1

end BADE

