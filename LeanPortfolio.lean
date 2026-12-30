import LeanPortfolio.RatInterval
import LeanPortfolio.SIDimensions
import LeanPortfolio.OperatorFrames
import LeanPortfolio.AuditMeta
import LeanPortfolio.SpecAuditBenchmarks

/-!
# LeanPortfolio — Root Module & Compile-Time Axiom Audit Gate

Imports all portfolio modules and executes `#audit_axioms` at compile time across
all flagship theorems. If any theorem ever acquires `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or a custom axiom, `lake build` fails immediately.
-/

-- =============================================================================
-- Compile-Time Hard Axiom Audit Gate (Executed Automatically by `lake build`)
-- =============================================================================

#audit_axioms
  LeanPortfolio.RatInterval.sq_nonneg
  LeanPortfolio.RatInterval.mul_inv
  LeanPortfolio.RatInterval.lt_div_iff_mul_lt
  LeanPortfolio.RatInterval.Interval.add_sound
  LeanPortfolio.RatInterval.Interval.sub_sound
  LeanPortfolio.RatInterval.Interval.mul_nonneg_sound
  LeanPortfolio.RatInterval.Interval.sq_nonneg_sound
  LeanPortfolio.RatInterval.Interval.disjoint_strict
  LeanPortfolio.RatInterval.cert_sqrt2_and_sqrt3_brackets
  LeanPortfolio.RatInterval.cert_inv_256pi_lt_inv_700
  LeanPortfolio.RatInterval.cert_sqrt2_plus_sqrt3_gt_pi

#audit_axioms
  LeanPortfolio.SIDimensions.Dim.mul_comm
  LeanPortfolio.SIDimensions.Dim.mul_assoc
  LeanPortfolio.SIDimensions.Dim.div_self
  LeanPortfolio.SIDimensions.Dim.pow_add
  LeanPortfolio.SIDimensions.si_electromagnetism_identities
  LeanPortfolio.SIDimensions.si_relativity_quantum_planck
  LeanPortfolio.SIDimensions.si_negative_refutations
  LeanPortfolio.SIDimensions.witness_ohm_power_36W

#audit_axioms
  LeanPortfolio.OperatorFrames.no_lower_frame_bound_of_inf_zero
  LeanPortfolio.OperatorFrames.frame_bounds_ordered
  LeanPortfolio.OperatorFrames.no_uniform_upper_bound_of_divergent_minorant
  LeanPortfolio.OperatorFrames.diagFrameWitness_isFrame
  LeanPortfolio.OperatorFrames.exact_biorthogonality
  LeanPortfolio.OperatorFrames.bessel_series_term_bound
  LeanPortfolio.OperatorFrames.young_sos_identity
  LeanPortfolio.OperatorFrames.young_exponent_nonneg

#audit_axioms
  LeanPortfolio.SpecAuditBenchmarks.naive_nat_sub_spec_is_false
  LeanPortfolio.SpecAuditBenchmarks.nat_sub_eq_zero_iff_eq_of_le
  LeanPortfolio.SpecAuditBenchmarks.unguarded_rat_div_cancel_is_false
  LeanPortfolio.SpecAuditBenchmarks.guarded_rat_div_cancel
  LeanPortfolio.SpecAuditBenchmarks.boundedPositiveSpec_sq_lt_100
  LeanPortfolio.SpecAuditBenchmarks.rewrite_under_forall_with_simp_only
  LeanPortfolio.SpecAuditBenchmarks.rewrite_under_lambda_with_conv
