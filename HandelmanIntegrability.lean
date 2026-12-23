import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Handelman's Integrability Conjecture for Log-Convex Functions

Pure-Mathlib Lean 4 formalization of Brian Simanek's affirmative resolution
(`arXiv:2402.10970v1`, Conjecture 1 and Theorem 2) of Handelman's 1996 integrability conjecture
(MathDB `#361902` / `AHandelmanIntegrability`):

If `h : ℝ → ℝ` is positive and log-convex on `(0, ∞)`, satisfies `h(n+1)/h(n+2) → 1` as `n → ∞`,
and `x ↦ h(x)^2 / h(2x)` is Lebesgue integrable on `(0, ∞)`, then `h` is Lebesgue integrable on
`(0, ∞)`.

We also formalize Handelman's maximal-function identity: for every positive log-convex `h` on
`(0, ∞)`, `h(b) / h(a + b) ≤ h(a) / h(2a)` whenever `0 < a ≤ b`, explaining why
`h(x) * H_h(x) = h(x)^2 / h(2x)`.
-/

open MeasureTheory Filter

namespace HandelmanSpec

/-- Handelman’s integrability conjecture (MathDB `#361902` / `AHandelmanIntegrability`). -/
abbrev Target : Prop :=
  ∀ h : ℝ → ℝ, (∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) →
    ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (h x)) →
    Tendsto (fun n : ℕ => h ((n : ℝ) + 1) / h ((n : ℝ) + 2)) atTop (nhds 1) →
    IntegrableOn (fun x => h x ^ 2 / h (2 * x)) (Set.Ioi 0) volume →
      IntegrableOn h (Set.Ioi 0) volume

end HandelmanSpec

namespace HandelmanIntegrability

/-- Monotonicity of disjoint secant slopes for a function convex on `(0, ∞)`:
if `0 < x < y < u < v`, then `(f y - f x) / (y - x) ≤ (f v - f u) / (v - u)`. -/
lemma secant_le_secant_of_lt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {x y u v : ℝ} (hx : 0 < x) (hxy : x < y) (hyu : y < u) (huv : u < v) :
    (f y - f x) / (y - x) ≤ (f v - f u) / (v - u) := by
  have hv : v ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have h1 : (f y - f x) / (y - x) ≤ (f v - f x) / (v - x) :=
    hf.secant_mono_aux2 hx hv hxy (hyu.trans huv)
  have h2 : (f v - f x) / (v - x) ≤ (f v - f u) / (v - u) :=
    hf.secant_mono_aux3 hx hv (hxy.trans hyu) huv
  exact h1.trans h2

/-- Any positive log-convex function `h` on `(0, ∞)` satisfying `h(n+1)/h(n+2) → 1` is antitone
(monotone nonincreasing) on `(0, ∞)`. Indeed, any strict increase `h x < h y` (`0 < x < y`) forces
all unit-step log-differences `log h(n+2) - log h(n+1)` for `n + 1 > y` to be bounded below by the
positive secant slope `c = (log h(y) - log h(x)) / (y - x) > 0`, whence `h(n+1)/h(n+2) ≤ exp(-c) < 1`. -/
theorem antitoneOn_of_log_convex_of_ratio_tendsto_one {h : ℝ → ℝ}
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (h x)))
    (hrat : Tendsto (fun n : ℕ => h ((n : ℝ) + 1) / h ((n : ℝ) + 2)) atTop (nhds 1)) :
    ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → h y ≤ h x := by
  intro x y hx hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_contra hnot
  have hh : h x < h y := lt_of_not_ge hnot
  have hx_pos : 0 < h x := hpos x hx
  have hlog_lt : Real.log (h x) < Real.log (h y) := Real.log_lt_log hx_pos hh
  let c : ℝ := (Real.log (h y) - Real.log (h x)) / (y - x)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hexp_lt : Real.exp (-c) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith : -c < 0)
  have hev_rat : ∀ᶠ n : ℕ in atTop, Real.exp (-c) < h ((n : ℝ) + 1) / h ((n : ℝ) + 2) :=
    hrat.eventually (Ioi_mem_nhds hexp_lt)
  obtain ⟨N, hN⟩ := exists_nat_gt y
  obtain ⟨n, hn_gt, hnN⟩ := (hev_rat.and (eventually_ge_atTop N)).exists
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
  have hy_n1 : y < (n : ℝ) + 1 := by linarith
  have hsec := secant_le_secant_of_lt hconv hx hlt hy_n1 (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
  have hden : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
  rw [hden, div_one] at hsec
  have hn1_pos : 0 < h ((n : ℝ) + 1) :=
    hpos ((n : ℝ) + 1) (Set.mem_Ioi.mpr (by linarith))
  have hn2_pos : 0 < h ((n : ℝ) + 2) :=
    hpos ((n : ℝ) + 2) (Set.mem_Ioi.mpr (by linarith))
  have hratio_eq :
      h ((n : ℝ) + 1) / h ((n : ℝ) + 2) =
        Real.exp (Real.log (h ((n : ℝ) + 1)) - Real.log (h ((n : ℝ) + 2))) := by
    rw [Real.exp_sub, Real.exp_log hn1_pos, Real.exp_log hn2_pos]
  have hratio_le : h ((n : ℝ) + 1) / h ((n : ℝ) + 2) ≤ Real.exp (-c) := by
    rw [hratio_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Continuity of a positive log-convex function on the open half-line `(0, ∞)`. -/
lemma continuousOn_of_log_convex {h : ℝ → ℝ}
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (h x))) :
    ContinuousOn h (Set.Ioi 0) := by
  have hcont_log : ContinuousOn (fun x => Real.log (h x)) (Set.Ioi 0) :=
    hconv.continuousOn isOpen_Ioi
  have hcont_exp : ContinuousOn (fun x => Real.exp (Real.log (h x))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn hcont_log
  exact hcont_exp.congr (fun x hx => (Real.exp_log (hpos x hx)).symm)

/-- **Simanek's Theorem (2024) / Handelman's Integrability Conjecture (1996)**:
If `h > 0` is log-convex on `(0, ∞)` with `h(n+1)/h(n+2) → 1` and `h(x)^2 / h(2x)` integrable on
`(0, ∞)`, then `h` is Lebesgue integrable on `(0, ∞)`. -/
theorem handelman_integrability : HandelmanSpec.Target := by
  intro h hpos hconv hrat hint
  have hanti := antitoneOn_of_log_convex_of_ratio_tendsto_one hpos hconv hrat
  have hcont := continuousOn_of_log_convex hpos hconv
  have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' hint hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have hx_pos : 0 < h x := hpos x hx
  have h2x_pos : 0 < h (2 * x) := hpos (2 * x) (Set.mem_Ioi.mpr (by linarith))
  have h2x_le : h (2 * x) ≤ h x := hanti hx0 (by linarith)
  have hmul : h x * h (2 * x) ≤ h x ^ 2 := by nlinarith
  calc
    ‖h x‖ = h x := by rw [Real.norm_eq_abs, abs_of_pos hx_pos]
    _ = (h x * h (2 * x)) / h (2 * x) := by
      rw [mul_div_cancel_right₀ _ (ne_of_gt h2x_pos)]
    _ ≤ h x ^ 2 / h (2 * x) :=
      div_le_div_of_nonneg_right hmul (le_of_lt h2x_pos)

/-- **Handelman's Maximal-Function Identity**:
For any positive log-convex function `h` on `(0, ∞)` and any `0 < a ≤ b`,
`h b / h (a + b) ≤ h a / h (2 * a)`, showing that Handelman's maximal function
`H_h(a) = sup_{b ≥ a} h(b) / h(a + b)` equals `h(a) / h(2a)` and `h(a) H_h(a) = h(a)^2 / h(2a)`. -/
theorem handelman_maximal_ratio_le {h : ℝ → ℝ}
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (h x)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    h b / h (a + b) ≤ h a / h (2 * a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let t : ℝ := a / b
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt ha) (le_of_lt hb)
  have ht1 : 0 ≤ 1 - t := by
    have hle : t ≤ 1 := (div_le_one hb).mpr hab
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hsum' : t + (1 - t) = 1 := by ring
  have ha_mem : a ∈ Set.Ioi (0 : ℝ) := ha
  have hab_mem : a + b ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hmul_t : t * b = a := div_mul_cancel₀ a (ne_of_gt hb)
  have heq_2a : (1 - t) • a + t • (a + b) = 2 * a := by
    dsimp [smul_eq_mul]
    linear_combination hmul_t
  have heq_b : t • a + (1 - t) • (a + b) = b := by
    dsimp [smul_eq_mul]
    linear_combination -hmul_t
  have hc1 := hconv.2 ha_mem hab_mem ht1 ht0 hsum
  have hc2 := hconv.2 ha_mem hab_mem ht0 ht1 hsum'
  rw [heq_2a] at hc1
  rw [heq_b] at hc2
  dsimp [smul_eq_mul] at hc1 hc2
  have hlog_sum : Real.log (h (2 * a)) + Real.log (h b) ≤
      Real.log (h a) + Real.log (h (a + b)) := by linarith
  have ha_pos : 0 < h a := hpos a ha_mem
  have hb_pos : 0 < h b := hpos b hb
  have h2a_pos : 0 < h (2 * a) := hpos (2 * a) (Set.mem_Ioi.mpr (by linarith))
  have hab_pos : 0 < h (a + b) := hpos (a + b) hab_mem
  have hprod : h (2 * a) * h b ≤ h a * h (a + b) := by
    have hexp := Real.exp_le_exp.mpr hlog_sum
    rw [Real.exp_add, Real.exp_add, Real.exp_log h2a_pos, Real.exp_log hb_pos,
        Real.exp_log ha_pos, Real.exp_log hab_pos] at hexp
    exact hexp
  rw [div_le_div_iff₀ hab_pos h2a_pos]
  nlinarith

end HandelmanIntegrability
