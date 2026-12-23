import HandelmanIntegrability
import Submission

open MeasureTheory Filter

theorem verify_handelman_target :
    ∀ h : ℝ → ℝ, (∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) →
      ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (h x)) →
      Tendsto (fun n : ℕ => h ((n : ℝ) + 1) / h ((n : ℝ) + 2)) atTop (nhds 1) →
      IntegrableOn (fun x => h x ^ 2 / h (2 * x)) (Set.Ioi 0) volume →
        IntegrableOn h (Set.Ioi 0) volume :=
  Submission.solution

#print axioms Submission.solution
#print axioms HandelmanIntegrability.handelman_integrability
#print axioms HandelmanIntegrability.handelman_maximal_ratio_le
