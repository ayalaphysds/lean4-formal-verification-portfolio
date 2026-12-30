# Lean 4 Formal Verification Portfolio

[![Lean 4 Verification CI](https://github.com/ayalaphysds/lean4-formal-verification-portfolio/actions/workflows/ci.yml/badge.svg)](https://github.com/ayalaphysds/lean4-formal-verification-portfolio/actions/workflows/ci.yml)

A self-contained, zero-`sorry`, zero-custom-axiom **Lean 4** (`v4.36.0`) portfolio showcasing formal verification engineering, dependent type design, certified pure-kernel interval arithmetic, Lean 4 metaprogramming (`Lean.Elab.Command`), and specification-integrity auditing for evaluating generated Lean 4 code.

Every flagship theorem in this repository is checked at **compile time** during `lake build` by a custom `#audit_axioms` elaborator command guaranteeing that no declaration depends on `sorryAx`, `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler`, or user-declared axioms—strictly restricting the trusted computing base to `{propext, Classical.choice, Quot.sound}` (or zero axioms).

---

## Quick Start

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain from [`lean-toolchain`](lean-toolchain)). Because the library has zero external dependencies, a full cold build finishes in seconds:

```bash
lake build
lake exe portfolio-audit
```

---

## Repository Architecture

| Module | Focus | Key Verified Results & Techniques |
| :--- | :--- | :--- |
| [`LeanPortfolio/RatInterval.lean`](LeanPortfolio/RatInterval.lean) | **Certified Rational Interval Arithmetic** | Dependent `Interval` type carrying `lo ≤ hi`; proved soundness theorems (`add_sound`, `neg_sound`, `sub_sound`, `scale_nonneg_sound`, `mul_nonneg_sound`, `sq_nonneg_sound`, `disjoint_strict`); kernel-transparent exact rationals `Q` verifying 15–20 digit enclosures for $\sqrt{2}$, $\sqrt{3}$, and $1/(256\pi) < 1/700$ strictly via kernel `decide` (no `Float`, no `native_decide`). |
| [`LeanPortfolio/SIDimensions.lean`](LeanPortfolio/SIDimensions.lean) | **Compile-Time SI Dimensional Analysis** | Dependent exponent vector `Dim` (`L, T, M, Q, Θ`) with proved abelian group & exponent laws (`mul_comm`, `mul_assoc`, `div_self`, `pow_add`); dimension-indexed `Qty (d : Dim)` preventing ill-typed physical additions at compile time; verified Maxwell/Faraday/Poynting, Planck, and thermodynamic identities plus negative refutations and constructive `Qty` witnesses. |
| [`LeanPortfolio/OperatorFrames.lean`](LeanPortfolio/OperatorFrames.lean) | **Operator Frame Bounds & Combinatorics** | `QuadraticFrameModel` with `no_lower_frame_bound_of_inf_zero`, `frame_bounds_ordered` ($A \le B$), divergence no-go theorem, and constructive tight-frame witness (`diagFrameWitness_isFrame`); abstract adjoint biorthogonality (`exact_biorthogonality`); factorial & Bessel term bound $(2k)!\nu! \le 4^k k!(k+\nu)!$ and exact sum-of-squares Young inequality (`young_sos_identity`). |
| [`LeanPortfolio/AuditMeta.lean`](LeanPortfolio/AuditMeta.lean) | **Lean 4 Metaprogramming & Custom Tactics** | Custom `#audit_axioms` elaborator command (`Lean.Elab.Command` + `Lean.collectAxioms`) that turns non-standard axioms (`sorryAx`, `Lean.ofReduceBool`, custom axioms) into hard compile-time errors during `lake build`; disciplined `pure_decide` macro. |
| [`LeanPortfolio/SpecAuditBenchmarks.lean`](LeanPortfolio/SpecAuditBenchmarks.lean) | **Auditing Generated Lean 4 Specifications** | Formal counterexamples and corrected reference specifications for four classic Lean 4 / LLM formalization pitfalls: `Nat` truncated subtraction (`3 - 5 = 0`), total division by zero (`x / 0 = 0`), vacuously true specs with `NonVacuousSpec` constructive witnesses, and rewriting under `fun`/`∀` binders via `simp only` and `conv`. |
| [`LeanPortfolio.lean`](LeanPortfolio.lean) | **Compile-Time Audit Suite** | Runs `#audit_axioms` across all 34 flagship theorems automatically on every `lake build`. |
| [`Main.lean`](Main.lean) | **Executable Audit Runner** | `lake exe portfolio-audit` printing a concise verification report. |

---

## Highlight: Compile-Time Axiom Enforcement (`#audit_axioms`)

Rather than relying on manual `#print axioms` inspection, [`LeanPortfolio/AuditMeta.lean`](LeanPortfolio/AuditMeta.lean) defines a compile-time command in `CommandElabM` that inspects the Lean `Environment` via `Lean.collectAxioms` and rejects any disallowed dependency directly inside `lake build`:

```lean
#audit_axioms
  LeanPortfolio.RatInterval.Interval.mul_nonneg_sound
  LeanPortfolio.RatInterval.cert_sqrt2_and_sqrt3_brackets
  LeanPortfolio.SIDimensions.si_electromagnetism_identities
  LeanPortfolio.OperatorFrames.bessel_series_term_bound
  LeanPortfolio.SpecAuditBenchmarks.guarded_rat_div_cancel
```

CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) additionally checks every `.lean` source file for zero occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom` declarations.

---

## Author

**Sebastián Ayala** ([@ayalaphysds](https://github.com/ayalaphysds)) — Lean 4 Developer & Theoretical Physicist specializing in formal verification, certified numerical-to-kernel bridges, and specification auditing.
