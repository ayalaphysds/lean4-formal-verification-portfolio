/-!
# Abstract Operator Frame Bounds, Biorthogonality & Combinatorial Inequalities

Pure-kernel Lean 4 formalizations of general functional-analytic and algebraic results:
1. **Abstract Quadratic Frame Models**: impossibility of a positive lower frame bound
   when the Rayleigh-quotient infimum vanishes, ordering `A ≤ B` of frame bounds,
   and divergence-based weighted no-go theorem, accompanied by explicit constructive
   witnesses showing all specifications are satisfiable and non-vacuous.
2. **Exact Adjoint Biorthogonality**: abstract synthesis/analysis duality on indexed modes.
3. **Combinatorial & Sum-of-Squares Inequalities**: factorial product bound
   `k! · ν! ≤ (k + ν)!`, central binomial bound `(2k)! ≤ 4^k (k!)²`, modified Bessel
   series term bound `(2k)! · ν! ≤ 4^k · k! · (k + ν)!`, and an exact sum-of-squares
   Young-type quadratic inequality.
-/

namespace LeanPortfolio.OperatorFrames

-- =============================================================================
-- 1. Abstract Quadratic Frame Bounds
-- =============================================================================

/-- Abstract quadratic form model of a frame operator `S` with `Rat`-valued norms. -/
structure QuadraticFrameModel (H : Type) where
  normSq : H → Rat
  frameForm : H → Rat
  normSq_nonneg : ∀ ψ, 0 ≤ normSq ψ
  frameForm_nonneg : ∀ ψ, 0 ≤ frameForm ψ

def IsLowerFrameBound {H : Type} (M : QuadraticFrameModel H) (A : Rat) : Prop :=
  0 < A ∧ ∀ ψ, A * M.normSq ψ ≤ M.frameForm ψ

def IsUpperBesselBound {H : Type} (M : QuadraticFrameModel H) (B : Rat) : Prop :=
  0 < B ∧ ∀ ψ, M.frameForm ψ ≤ B * M.normSq ψ

def IsFrame {H : Type} (M : QuadraticFrameModel H) (A B : Rat) : Prop :=
  IsLowerFrameBound M A ∧ IsUpperBesselBound M B

/-- If states exist with arbitrarily small Rayleigh quotient `frameForm / normSq`,
    no strictly positive lower frame bound `A > 0` can exist. -/
theorem no_lower_frame_bound_of_inf_zero {H : Type} (M : QuadraticFrameModel H)
    (hinf : ∀ ε : Rat, 0 < ε → ∃ ψ : H, 0 < M.normSq ψ ∧ M.frameForm ψ < ε * M.normSq ψ) :
    ¬ ∃ A : Rat, IsLowerFrameBound M A := by
  rintro ⟨A, hApos, hA⟩
  obtain ⟨ψ, _, hlt⟩ := hinf A hApos
  exact Rat.not_le.mpr hlt (hA ψ)

theorem not_a_frame_of_inf_zero {H : Type} (M : QuadraticFrameModel H)
    (hinf : ∀ ε : Rat, 0 < ε → ∃ ψ : H, 0 < M.normSq ψ ∧ M.frameForm ψ < ε * M.normSq ψ) :
    ∀ A B : Rat, ¬ IsFrame M A B := by
  intro A B hF
  exact no_lower_frame_bound_of_inf_zero M hinf ⟨A, hF.1⟩

/-- Whenever a non-zero vector (`normSq ψ > 0`) exists, frame bounds satisfy `A ≤ B`. -/
theorem frame_bounds_ordered {H : Type} (M : QuadraticFrameModel H) {A B : Rat}
    (hF : IsFrame M A B) (ψ : H) (hpos : 0 < M.normSq ψ) :
    A ≤ B := by
  have h1 : A * M.normSq ψ ≤ B * M.normSq ψ :=
    Rat.le_trans (hF.1.2 ψ) (hF.2.2 ψ)
  have hne : M.normSq ψ ≠ 0 := by
    intro hz
    rw [hz] at hpos
    exact Rat.lt_irrefl hpos
  have hinv_nn : 0 ≤ (M.normSq ψ)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  have hmul := Rat.mul_le_mul_of_nonneg_right h1 hinv_nn
  rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, Rat.mul_one] at hmul
  exact hmul

/-- Divergence obstruction: if `A · J(n) ≤ P(n)` for `A > 0` and an unbounded sequence `J`,
    then `P` cannot admit any uniform finite upper bound `C`. -/
theorem no_uniform_upper_bound_of_divergent_minorant
    (A : Rat) (hA : 0 < A) (J P : Nat → Rat)
    (hminor : ∀ n, A * J n ≤ P n)
    (hdiv : ∀ M : Rat, ∃ n, M < J n) :
    ¬ ∃ C : Rat, ∀ n, P n ≤ C := by
  rintro ⟨C, hC⟩
  have hAne : A ≠ 0 := by
    intro hz; rw [hz] at hA; exact Rat.lt_irrefl hA
  obtain ⟨n, hn⟩ := hdiv (C * A⁻¹)
  have hle : A * J n ≤ C := Rat.le_trans (hminor n) (hC n)
  have hinv_nn : 0 ≤ A⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hA)
  have hmul : (A * J n) * A⁻¹ ≤ C * A⁻¹ := Rat.mul_le_mul_of_nonneg_right hle hinv_nn
  have hleft : (A * J n) * A⁻¹ = J n := by
    have hinv : A * A⁻¹ = 1 := Rat.mul_inv_cancel _ hAne
    grind
  rw [hleft] at hmul
  exact Rat.not_le.mpr hn hmul

/-- Constructive non-vacuity witness: a tight frame on `Rat × Rat` with `A = 2`, `B = 3`. -/
def diagFrameWitness : QuadraticFrameModel (Rat × Rat) where
  normSq v := v.1 * v.1 + v.2 * v.2
  frameForm v := 2 * (v.1 * v.1) + 3 * (v.2 * v.2)
  normSq_nonneg v := by
    have h1 : 0 ≤ v.1 * v.1 := by
      by_cases hx : 0 ≤ v.1
      · exact Rat.mul_nonneg hx hx
      · have : 0 ≤ -v.1 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.1) * (-v.1) = v.1 * v.1 := by grind
        rw [← heq]; exact hm
    have h2 : 0 ≤ v.2 * v.2 := by
      by_cases hy : 0 ≤ v.2
      · exact Rat.mul_nonneg hy hy
      · have : 0 ≤ -v.2 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.2) * (-v.2) = v.2 * v.2 := by grind
        rw [← heq]; exact hm
    grind
  frameForm_nonneg v := by
    have h1 : 0 ≤ v.1 * v.1 := by
      by_cases hx : 0 ≤ v.1
      · exact Rat.mul_nonneg hx hx
      · have : 0 ≤ -v.1 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.1) * (-v.1) = v.1 * v.1 := by grind
        rw [← heq]; exact hm
    have h2 : 0 ≤ v.2 * v.2 := by
      by_cases hy : 0 ≤ v.2
      · exact Rat.mul_nonneg hy hy
      · have : 0 ≤ -v.2 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.2) * (-v.2) = v.2 * v.2 := by grind
        rw [← heq]; exact hm
    grind

theorem diagFrameWitness_isFrame : IsFrame diagFrameWitness 2 3 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · intro v
    have h2 : 0 ≤ v.2 * v.2 := by
      by_cases hy : 0 ≤ v.2
      · exact Rat.mul_nonneg hy hy
      · have : 0 ≤ -v.2 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.2) * (-v.2) = v.2 * v.2 := by grind
        rw [← heq]; exact hm
    dsimp [diagFrameWitness]
    grind
  · intro v
    have h1 : 0 ≤ v.1 * v.1 := by
      by_cases hx : 0 ≤ v.1
      · exact Rat.mul_nonneg hx hx
      · have : 0 ≤ -v.1 := by grind
        have hm := Rat.mul_nonneg this this
        have heq : (-v.1) * (-v.1) = v.1 * v.1 := by grind
        rw [← heq]; exact hm
    dsimp [diagFrameWitness]
    grind

-- =============================================================================
-- 2. Exact Adjoint Biorthogonality on Indexed Bases
-- =============================================================================

/-- Abstract biorthogonality: if `(T, T_star)` is an adjoint pair, `T_star (D b) = e b`,
    and `e` is orthonormal on index type `ι`, then `ipK (T (e a)) (D b) = δ_{a,b}`. -/
theorem exact_biorthogonality {H K ι : Type} [DecidableEq ι]
    (ipH : H → H → Rat) (ipK : K → K → Rat)
    (T : H → K) (T_star : K → H)
    (hadj : ∀ ψ d, ipK (T ψ) d = ipH ψ (T_star d))
    (e : ι → H) (D : ι → K)
    (horth : ∀ a b, ipH (e a) (e b) = if a = b then 1 else 0)
    (hsyn : ∀ b, T_star (D b) = e b) :
    ∀ a b : ι, ipK (T (e a)) (D b) = if a = b then 1 else 0 := by
  intro a b
  rw [hadj, hsyn, horth]

-- =============================================================================
-- 3. Combinatorial Factorial & Sum-of-Squares Inequalities
-- =============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Factorial supermultiplicativity: `k! · ν! ≤ (k + ν)!` for all `k, ν ∈ ℕ`. -/
theorem fact_mul_le_fact_add (k ν : Nat) : fact k * fact ν ≤ fact (k + ν) := by
  induction k with
  | zero => simp only [fact, Nat.one_mul, Nat.zero_add, Nat.le_refl]
  | succ m ih =>
    have hstep : m + 1 ≤ m + 1 + ν := Nat.le_add_right (m + 1) ν
    have hmul : (m + 1) * (fact m * fact ν) ≤ (m + 1 + ν) * fact (m + ν) :=
      Nat.mul_le_mul hstep ih
    have heq1 : fact (m + 1) * fact ν = (m + 1) * (fact m * fact ν) := by
      simp only [fact, Nat.mul_assoc]
    have heq2 : fact (m + 1 + ν) = (m + 1 + ν) * fact (m + ν) := by
      have hadd : m + 1 + ν = (m + ν) + 1 := by omega
      rw [hadd, fact]
    rw [heq1, heq2]
    exact hmul

/-- Central binomial factorial inequality: `(2k)! ≤ 4^k · (k!)²` for all `k ∈ ℕ`. -/
theorem double_fact_le_pow4_sq (k : Nat) : fact (2 * k) ≤ 4 ^ k * (fact k * fact k) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have h2 : fact (2 * (m + 1)) = (2 * m + 2) * ((2 * m + 1) * fact (2 * m)) := by
      rw [h1, fact, fact]
    have hcoeff : (2 * m + 2) * (2 * m + 1) ≤ 4 * ((m + 1) * (m + 1)) := by
      have hle : 2 * m + 1 ≤ 2 * m + 2 := by omega
      have hmul := Nat.mul_le_mul_left (2 * m + 2) hle
      have h4 : (2 * m + 2) * (2 * m + 2) = 4 * ((m + 1) * (m + 1)) := by
        have ha : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [ha]
        calc
          2 * (m + 1) * (2 * (m + 1)) = 2 * 2 * ((m + 1) * (m + 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 4 * ((m + 1) * (m + 1)) := by rfl
      omega
    have hprod :
        (2 * m + 2) * (2 * m + 1) * fact (2 * m)
          ≤ 4 * ((m + 1) * (m + 1)) * (4 ^ m * (fact m * fact m)) :=
      Nat.mul_le_mul hcoeff ih
    have hlhs : fact (2 * (m + 1)) = (2 * m + 2) * (2 * m + 1) * fact (2 * m) := by
      rw [h2, Nat.mul_assoc]
    have hrhs :
        4 * ((m + 1) * (m + 1)) * (4 ^ m * (fact m * fact m))
          = 4 ^ (m + 1) * (fact (m + 1) * fact (m + 1)) := by
      simp only [fact, Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, ← hrhs]
    exact hprod

/-- Term-by-term inequality underlying the modified Bessel bound `I_ν(z) ≤ ((z/2)^ν / ν!) cosh(z)`:
    `(2k)! · ν! ≤ 4^k · k! · (k + ν)!` for all `k, ν ∈ ℕ`. -/
theorem bessel_series_term_bound (k ν : Nat) :
    fact (2 * k) * fact ν ≤ 4 ^ k * fact k * fact (k + ν) := by
  have h1 := Nat.mul_le_mul_right (fact ν) (double_fact_le_pow4_sq k)
  have h2 := Nat.mul_le_mul_left (4 ^ k * fact k) (fact_mul_le_fact_add k ν)
  have hassoc1 : 4 ^ k * (fact k * fact k) * fact ν = 4 ^ k * fact k * (fact k * fact ν) := by
    simp only [Nat.mul_assoc]
  rw [hassoc1] at h1
  exact Nat.le_trans h1 h2

/-- Exact sum-of-squares algebraic identity for Young-type quadratic exponent bounds. -/
theorem young_sos_identity (R r w wpsi : Int) :
    (wpsi ^ 2 + w ^ 2) * wpsi ^ 2 * (R - r) ^ 2
      - w ^ 2 * wpsi ^ 2 * R ^ 2
      + w ^ 2 * (wpsi ^ 2 + w ^ 2) * r ^ 2
    = (wpsi ^ 2 * R - (wpsi ^ 2 + w ^ 2) * r) ^ 2 := by
  grind

theorem int_sq_nonneg (a : Int) : 0 ≤ a ^ 2 := by
  have hsq : a ^ 2 = a * a := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hsq]
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [this]
    exact Int.natCast_nonneg _

theorem young_exponent_nonneg (R r w wpsi : Int) :
    w ^ 2 * wpsi ^ 2 * R ^ 2
      ≤ (wpsi ^ 2 + w ^ 2) * wpsi ^ 2 * (R - r) ^ 2
        + w ^ 2 * (wpsi ^ 2 + w ^ 2) * r ^ 2 := by
  have hid := young_sos_identity R r w wpsi
  have hsq : 0 ≤ (wpsi ^ 2 * R - (wpsi ^ 2 + w ^ 2) * r) ^ 2 := int_sq_nonneg _
  omega

end LeanPortfolio.OperatorFrames
