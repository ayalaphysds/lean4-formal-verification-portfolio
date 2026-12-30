/-!
# Certified Rational Arithmetic & Pure-Kernel Interval Enclosures

Provides two complementary layers in pure Lean 4 (zero external dependencies,
zero `sorry`, zero `native_decide`, zero custom axioms):

1. **Order & Algebraic Lemmas on `Rat`**, plus a dependent closed-interval type
   `Interval` carrying its ordering invariant `lo ≤ hi` and machine-checked
   soundness theorems (`add_sound`, `neg_sound`, `sub_sound`, `scale_nonneg_sound`,
   `mul_nonneg_sound`, `sq_nonneg_sound`, `disjoint_strict`).
2. **Kernel-Transparent Exact Rationals `Q`** with `Decidable` order predicates
   designed for verifying outward-rounded numerical bounds (e.g. exported from
   `python-flint` Arb or `mpmath.iv`) strictly inside the Lean 4 kernel via `decide`,
   never relying on opaque `Float` or compiler-trusted `native_decide`.
-/

namespace LeanPortfolio.RatInterval

-- =============================================================================
-- 1. Algebraic & Order Lemmas on `Rat`
-- =============================================================================

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact hmul

theorem sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases hpos : 0 < x
  · exact Rat.mul_pos hpos hpos
  · have hneg : 0 < -x := by grind
    have hmul := Rat.mul_pos hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact hmul

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  rw [Rat.div_def]
  exact Rat.mul_pos ha hinv

theorem mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases Rat.mul_eq_zero.mp h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem mul_inv (a b : Rat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      have h1 : (a * b) * (a * b)⁻¹ = 1 := Rat.mul_inv_cancel (a * b) hab
      have h2 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
        have ha1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha
        have hb1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
        calc
          (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
          _ = 1 * 1 := by rw [ha1, hb1]
          _ = 1 := by grind
      have h3 : (a * b) * ((a * b)⁻¹ - a⁻¹ * b⁻¹) = 0 := by grind
      cases Rat.mul_eq_zero.mp h3 with
      | inl h => exact False.elim (hab h)
      | inr h => grind

theorem div_lt_div_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  have hdiff : 0 < b - a := by grind
  have hq : 0 < (b - a) / c := div_pos hdiff hc
  have hsplit : (b - a) / c = b / c - a / c := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  grind

theorem mul_lt_mul_of_pos_right {a b c : Rat} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hdiff : 0 < b - a := by grind
  have hm := Rat.mul_pos hdiff hc
  grind

theorem mul_lt_mul_of_pos_left {a b c : Rat} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hdiff : 0 < b - a := by grind
  have hm := Rat.mul_pos hc hdiff
  grind

theorem lt_div_iff_mul_lt {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    have hcancel : (b / c) * c = b := by
      rw [Rat.div_def]
      have : c⁻¹ * c = 1 := Rat.inv_mul_cancel c hne
      calc
        (b * c⁻¹) * c = b * (c⁻¹ * c) := by grind
        _ = b * 1 := by rw [this]
        _ = b := by grind
    rw [hcancel] at hm
    exact hm
  · intro h
    have hd := div_lt_div_of_pos_right h hc
    have hcancel : (a * c) / c = a := by
      rw [Rat.div_def]
      have : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hne
      calc
        (a * c) * c⁻¹ = a * (c * c⁻¹) := by grind
        _ = a * 1 := by rw [this]
        _ = a := by grind
    rw [hcancel] at hd
    exact hd

theorem div_lt_iff_lt_mul {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := by grind
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    have hcancel : (a / b) * b = a := by
      rw [Rat.div_def]
      have : b⁻¹ * b = 1 := Rat.inv_mul_cancel b hne
      calc
        (a * b⁻¹) * b = a * (b⁻¹ * b) := by grind
        _ = a * 1 := by rw [this]
        _ = a := by grind
    rw [hcancel] at hm
    exact hm
  · intro h
    have hd := div_lt_div_of_pos_right h hb
    have hcancel : (c * b) / b = c := by
      rw [Rat.div_def]
      have : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
      calc
        (c * b) * b⁻¹ = c * (b * b⁻¹) := by grind
        _ = c * 1 := by rw [this]
        _ = c := by grind
    rw [hcancel] at hd
    exact hd

-- =============================================================================
-- 2. Dependent Closed Intervals & Soundness Theorems
-- =============================================================================

/-- A closed rational interval `[lo, hi]` carrying its proof of validity `lo ≤ hi`. -/
structure Interval where
  lo : Rat
  hi : Rat
  valid : lo ≤ hi
deriving Repr

namespace Interval

/-- Membership predicate `x ∈ [I.lo, I.hi]`. -/
def mem (x : Rat) (I : Interval) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Exact point interval `[x, x]`. -/
def singleton (x : Rat) : Interval :=
  ⟨x, x, Rat.le_refl⟩

theorem mem_singleton (x : Rat) : mem x (singleton x) :=
  ⟨Rat.le_refl, Rat.le_refl⟩

/-- Width `hi - lo`, always non-negative by the interval invariant. -/
def width (I : Interval) : Rat :=
  I.hi - I.lo

theorem width_nonneg (I : Interval) : 0 ≤ I.width := by
  have h := I.valid
  unfold width
  grind

/-- Sound interval addition. -/
def add (I J : Interval) : Interval :=
  ⟨I.lo + J.lo, I.hi + J.hi, by have h1 := I.valid; have h2 := J.valid; grind⟩

theorem add_sound {x y : Rat} {I J : Interval} (hx : mem x I) (hy : mem y J) :
    mem (x + y) (add I J) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  constructor <;> dsimp [add] <;> grind

/-- Sound interval negation. -/
def neg (I : Interval) : Interval :=
  ⟨-I.hi, -I.lo, by have h := I.valid; grind⟩

theorem neg_sound {x : Rat} {I : Interval} (hx : mem x I) :
    mem (-x) (neg I) := by
  rcases hx with ⟨hx1, hx2⟩
  constructor <;> dsimp [neg] <;> grind

/-- Sound interval subtraction `I - J = I + (-J)`. -/
def sub (I J : Interval) : Interval :=
  add I (neg J)

theorem sub_sound {x y : Rat} {I J : Interval} (hx : mem x I) (hy : mem y J) :
    mem (x - y) (sub I J) := by
  have h := add_sound hx (neg_sound hy)
  have heq : x + -y = x - y := by grind
  rw [heq] at h
  exact h

/-- Scaling by a non-negative rational `c ≥ 0`. -/
def scaleNonneg (c : Rat) (hc : 0 ≤ c) (I : Interval) : Interval :=
  ⟨c * I.lo, c * I.hi, Rat.mul_le_mul_of_nonneg_left I.valid hc⟩

theorem scale_nonneg_sound {c x : Rat} {I : Interval} (hc : 0 ≤ c) (hx : mem x I) :
    mem (c * x) (scaleNonneg c hc I) := by
  rcases hx with ⟨hx1, hx2⟩
  exact ⟨Rat.mul_le_mul_of_nonneg_left hx1 hc, Rat.mul_le_mul_of_nonneg_left hx2 hc⟩

/-- Multiplication of two non-negative intervals (`0 ≤ I.lo` and `0 ≤ J.lo`). -/
def mulNonneg (I J : Interval) (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : Interval :=
  ⟨I.lo * J.lo, I.hi * J.hi, by
    have hIhi : 0 ≤ I.hi := Rat.le_trans hI I.valid
    have h1 : I.lo * J.lo ≤ I.hi * J.lo := Rat.mul_le_mul_of_nonneg_right I.valid hJ
    have h2 : I.hi * J.lo ≤ I.hi * J.hi := Rat.mul_le_mul_of_nonneg_left J.valid hIhi
    exact Rat.le_trans h1 h2⟩

theorem mul_nonneg_sound {x y : Rat} {I J : Interval}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hx : mem x I) (hy : mem y J) :
    mem (x * y) (mulNonneg I J hI hJ) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have hx0 : 0 ≤ x := Rat.le_trans hI hx1
  have hIhi : 0 ≤ I.hi := Rat.le_trans hI I.valid
  constructor
  · dsimp [mulNonneg]
    have h1 : I.lo * J.lo ≤ x * J.lo := Rat.mul_le_mul_of_nonneg_right hx1 hJ
    have h2 : x * J.lo ≤ x * y := Rat.mul_le_mul_of_nonneg_left hy1 hx0
    exact Rat.le_trans h1 h2
  · dsimp [mulNonneg]
    have h1 : x * y ≤ x * J.hi := Rat.mul_le_mul_of_nonneg_left hy2 hx0
    have h2 : x * J.hi ≤ I.hi * J.hi :=
      Rat.mul_le_mul_of_nonneg_right hx2 (Rat.le_trans hJ J.valid)
    exact Rat.le_trans h1 h2

/-- Squaring a non-negative interval. -/
def sqNonneg (I : Interval) (hI : 0 ≤ I.lo) : Interval :=
  mulNonneg I I hI hI

theorem sq_nonneg_sound {x : Rat} {I : Interval} (hI : 0 ≤ I.lo) (hx : mem x I) :
    mem (x * x) (sqNonneg I hI) :=
  mul_nonneg_sound hI hI hx hx

/-- Certified strict separation: if `I.hi < J.lo`, then every `x ∈ I` is strictly below every `y ∈ J`. -/
theorem disjoint_strict {x y : Rat} {I J : Interval}
    (hsep : I.hi < J.lo) (hx : mem x I) (hy : mem y J) : x < y := by
  rcases hx with ⟨_, hx2⟩
  rcases hy with ⟨hy1, _⟩
  grind

end Interval

-- =============================================================================
-- 3. Kernel-Transparent Exact Rationals `Q` (Pure `decide`, Zero `ofReduceBool`)
-- =============================================================================

/--
Exact rational number carrying `den_pos : 0 < den` with decidable order relations
evaluated purely inside the Lean 4 kernel (`decide`), avoiding opaque `Float`
and compiler-trusted `native_decide`.
-/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den := by decide
deriving Repr

namespace Q

def reduce (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨n, d, hd⟩

def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := reduce n d hd
def add (a b : Q) : Q := reduce (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := reduce (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : Q) : Q :=
  if h : 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

def div (a b : Q) : Q := mul a (inv b)

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : Q) : Decidable (eqv a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Q) : Decidable (lt a b) := inferInstanceAs (Decidable (_ < _))
instance (a b : Q) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- Soundness of rational cross-multiplication order: `lt` is irreflexive and asymmetric. -/
theorem lt_irrefl (a : Q) : ¬ lt a a := by
  unfold lt; omega

theorem lt_asymm {a b : Q} (h : lt a b) : ¬ lt b a := by
  unfold lt at *; omega

end Q

-- =============================================================================
-- 4. Pure-Kernel Certified Numerical Certificates (`decide` Only)
-- =============================================================================

/-- 20-digit outward-rounded rational enclosure of `π`. -/
def piLo : Q := Q.mkQ 314159265358979323846 100000000000000000000
def piHi : Q := Q.mkQ 314159265358979323847 100000000000000000000

/-- 15-digit outward-rounded rational enclosure of `√2`. -/
def sqrt2Lo : Q := Q.mkQ 1414213562373095 1000000000000000
def sqrt2Hi : Q := Q.mkQ 1414213562373096 1000000000000000

/-- 15-digit outward-rounded rational enclosure of `√3`. -/
def sqrt3Lo : Q := Q.mkQ 1732050807568877 1000000000000000
def sqrt3Hi : Q := Q.mkQ 1732050807568878 1000000000000000

/-- Kernel-certified algebraic brackets for `√2` and `√3` (zero `Float`, zero `native_decide`). -/
theorem cert_sqrt2_and_sqrt3_brackets :
    Q.lt (Q.mul sqrt2Lo sqrt2Lo) (Q.mkQ 2 1) ∧
    Q.lt (Q.mkQ 2 1) (Q.mul sqrt2Hi sqrt2Hi) ∧
    Q.lt (Q.mul sqrt3Lo sqrt3Lo) (Q.mkQ 3 1) ∧
    Q.lt (Q.mkQ 3 1) (Q.mul sqrt3Hi sqrt3Hi) := by
  decide

/-- Kernel-certified strict separation: `1 / (256 * π) < 1 / 700` from outward-rounded `π` bounds. -/
theorem cert_inv_256pi_lt_inv_700 :
    Q.lt piLo piHi ∧
    Q.lt (Q.mkQ 700 1) (Q.mul (Q.mkQ 256 1) piLo) ∧
    Q.lt (Q.div (Q.mkQ 1 1) (Q.mul (Q.mkQ 256 1) piLo)) (Q.mkQ 1 700) := by
  decide

/-- Kernel-certified AM-GM separation: `√2 + √3 > 3.146264 > π`. -/
theorem cert_sqrt2_plus_sqrt3_gt_pi :
    Q.lt piHi (Q.add sqrt2Lo sqrt3Lo) ∧
    Q.lt (Q.mkQ 3146264 1000000) (Q.add sqrt2Lo sqrt3Lo) := by
  decide

end LeanPortfolio.RatInterval
