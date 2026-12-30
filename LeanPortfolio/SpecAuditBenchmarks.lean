import LeanPortfolio.AuditMeta

/-!
# Specification Integrity Benchmarks (Auditing Generated Lean 4 Code)

Demonstrates four common failure modes when reviewing or authoring Lean 4
formalizations (especially LLM-generated specifications and proofs), pairing
each defect with a formal counterexample and its corrected, machine-checked
reference solution:

1. **`Nat` Truncated Subtraction Trap** (`3 - 5 = 0` hiding missing `b ≤ a` guards).
2. **Total Division by Zero** (`x / 0 = 0` hiding missing `y ≠ 0` domain hypotheses).
3. **Vacuously True Specifications** (contradictory hypotheses proving `0 = 1`)
   remediated by explicit constructive `Witness` instances.
4. **Rewriting Under Binders (`fun` / `∀`)** using `simp only` and `conv` where
   plain `rw` cannot enter bound scopes.
-/

namespace LeanPortfolio.SpecAuditBenchmarks

-- =============================================================================
-- Pitfall 1: `Nat` Truncated Subtraction (`3 - 5 = 0`)
-- =============================================================================

/-- In Lean 4, natural number subtraction saturates at zero. -/
theorem nat_sub_truncates : (3 : Nat) - 5 = 0 := by pure_decide

/-- Disproof of the naive specification `∀ a b : Nat, a - b = 0 → a = b`. -/
theorem naive_nat_sub_spec_is_false :
    ¬ (∀ a b : Nat, a - b = 0 → a = b) := by
  intro h
  have hbad : (3 : Nat) = 5 := h 3 5 (by decide)
  omega

/-- Reference fix A: include the explicit domain guard `b ≤ a`. -/
theorem nat_sub_eq_zero_iff_eq_of_le {a b : Nat} (hle : b ≤ a) :
    a - b = 0 ↔ a = b := by
  omega

/-- Reference fix B: work over `Int` when exact signed subtraction is intended. -/
theorem int_sub_eq_zero_iff_eq (a b : Int) :
    a - b = 0 ↔ a = b := by
  omega

-- =============================================================================
-- Pitfall 2: Total Division by Zero (`x / 0 = 0`)
-- =============================================================================

/-- In Lean 4's total division convention, `x / 0 = 0`. -/
theorem rat_div_zero_is_zero (x : Rat) : x / 0 = 0 := by
  rw [Rat.div_def]
  simp

/-- Disproof of the unguarded cancellation claim `∀ x y : Rat, (x / y) * y = x`. -/
theorem unguarded_rat_div_cancel_is_false :
    ¬ (∀ x y : Rat, (x / y) * y = x) := by
  intro h
  have hbad : ((1 : Rat) / 0) * 0 = 1 := h 1 0
  have hzero : ((1 : Rat) / 0) * 0 = 0 := by
    rw [rat_div_zero_is_zero]
    simp
  rw [hzero] at hbad
  grind

/-- Reference fix: explicitly require `hy : y ≠ 0`. -/
theorem guarded_rat_div_cancel {x y : Rat} (hy : y ≠ 0) :
    (x / y) * y = x := by
  rw [Rat.div_def]
  have hinv : y⁻¹ * y = 1 := Rat.inv_mul_cancel y hy
  calc
    (x * y⁻¹) * y = x * (y⁻¹ * y) := by grind
    _ = x * 1 := by rw [hinv]
    _ = x := by grind

-- =============================================================================
-- Pitfall 3: Vacuously True Specs vs. Constructive Witness Discipline
-- =============================================================================

/-- Contradictory hypotheses compile with zero `sorry` while proving `0 = 1`. -/
theorem vacuous_spec_proves_absurdity (x : Int) (hneg : x < 0) (hpos : 0 < x) :
    (0 : Nat) = 1 := by
  omega

/-- Disciplined specification bundle pairing a predicate `P` with an explicit
    constructive witness certifying non-vacuity before proving downstream properties. -/
structure NonVacuousSpec (α : Type) where
  prop : α → Prop
  witness : α
  witness_valid : prop witness

/-- Example non-vacuous spec: positive strict upper-bounded integers `0 < x ∧ x < 10`. -/
def boundedPositiveSpec : NonVacuousSpec Int where
  prop x := 0 < x ∧ x < 10
  witness := 5
  witness_valid := by omega

theorem boundedPositiveSpec_sq_lt_100 (x : Int) (hx : boundedPositiveSpec.prop x) :
    x * x < 100 := by
  rcases hx with ⟨h1, h2⟩
  have hle : x ≤ 9 := by omega
  have hge : 1 ≤ x := by omega
  have hmul : x * x ≤ 9 * 9 := by
    have h1' : x * x ≤ x * 9 := Int.mul_le_mul_of_nonneg_left hle (by omega)
    have h2' : x * 9 ≤ 9 * 9 := Int.mul_le_mul_of_nonneg_right hle (by omega)
    exact Int.le_trans h1' h2'
  omega

-- =============================================================================
-- Pitfall 4: Rewriting Under Binders (`simp only` and `conv`)
-- =============================================================================

/-- Using `simp only` to rewrite cleanly inside a `∀`-quantified binder where plain `rw` fails. -/
theorem rewrite_under_forall_with_simp_only (f : Nat → Nat)
    (hf : ∀ n, f (n + 0) = n) :
    ∀ n, f n = n := by
  simp only [Nat.add_zero] at hf
  exact hf

/-- Using `conv` to target a rewrite strictly inside a lambda (`fun`) body. -/
theorem rewrite_under_lambda_with_conv :
    (fun n : Nat => n + 0 + 1) = (fun n : Nat => n + 1) := by
  conv =>
    lhs
    ext n
    rw [Nat.add_zero]

end LeanPortfolio.SpecAuditBenchmarks
