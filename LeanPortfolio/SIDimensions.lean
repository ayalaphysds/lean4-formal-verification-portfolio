/-!
# Compile-Time SI Dimensional Analysis via Dependent Types

Implements a type-safe SI dimensional algebra (`Dim`, `Qty d`) in pure Lean 4:
- Dimensions are integer exponent tuples `(L, T, M, Q, Θ)` covering length, time,
  mass, electric charge, and thermodynamic temperature.
- `Dim` satisfies proved abelian group laws (`mul_comm`, `mul_assoc`, `mul_one`,
  `mul_div_self`, `pow_add`, `pow_zero`, `pow_one`).
- `Qty (d : Dim)` indexes rational values by their SI dimension so dimensionally
  inconsistent operations (e.g. adding a length to a time) fail at compile time.
- Includes machine-checked classical, relativistic, electromagnetic, Planck-scale,
  and thermodynamic dimensional identities, negative refutations, and constructive
  `Qty`-typed witnesses.
-/

namespace LeanPortfolio.SIDimensions

/-- SI base-exponent vector: Length `L`, Time `T`, Mass `M`, Electric Charge `Q`, Temperature `Θ`. -/
structure Dim where
  L : Int
  T : Int
  M : Int
  Q : Int
  Θ : Int
deriving DecidableEq, Repr

namespace Dim

def one : Dim := ⟨0, 0, 0, 0, 0⟩
def length : Dim := ⟨1, 0, 0, 0, 0⟩
def time : Dim := ⟨0, 1, 0, 0, 0⟩
def mass : Dim := ⟨0, 0, 1, 0, 0⟩
def charge : Dim := ⟨0, 0, 0, 1, 0⟩
def temp : Dim := ⟨0, 0, 0, 0, 1⟩

def mul (a b : Dim) : Dim :=
  ⟨a.L + b.L, a.T + b.T, a.M + b.M, a.Q + b.Q, a.Θ + b.Θ⟩

def div (a b : Dim) : Dim :=
  ⟨a.L - b.L, a.T - b.T, a.M - b.M, a.Q - b.Q, a.Θ - b.Θ⟩

def inv (a : Dim) : Dim :=
  ⟨-a.L, -a.T, -a.M, -a.Q, -a.Θ⟩

def pow (a : Dim) (n : Int) : Dim :=
  ⟨n * a.L, n * a.T, n * a.M, n * a.Q, n * a.Θ⟩

instance : HMul Dim Dim Dim := ⟨Dim.mul⟩
instance : HDiv Dim Dim Dim := ⟨Dim.div⟩
instance : HPow Dim Int Dim := ⟨Dim.pow⟩

-- =============================================================================
-- Abelian Group & Exponent Laws for `Dim`
-- =============================================================================

theorem mul_comm (a b : Dim) : a * b = b * a := by
  cases a; cases b
  dsimp [HMul.hMul, Dim.mul]
  congr 1 <;> omega

theorem mul_assoc (a b c : Dim) : (a * b) * c = a * (b * c) := by
  cases a; cases b; cases c
  dsimp [HMul.hMul, Dim.mul]
  congr 1 <;> omega

theorem mul_one (a : Dim) : a * one = a := by
  cases a
  dsimp [HMul.hMul, Dim.mul, Dim.one]
  congr 1 <;> omega

theorem one_mul (a : Dim) : one * a = a := by
  rw [mul_comm, mul_one]

theorem div_self (a : Dim) : a / a = one := by
  cases a
  dsimp [HDiv.hDiv, Dim.div, Dim.one]
  congr 1 <;> omega

theorem mul_inv_self (a : Dim) : a * inv a = one := by
  cases a
  dsimp [HMul.hMul, Dim.mul, Dim.inv, Dim.one]
  congr 1 <;> omega

theorem pow_zero (a : Dim) : a ^ (0 : Int) = one := by
  cases a
  dsimp [HPow.hPow, Dim.pow, Dim.one]
  congr 1 <;> simp

theorem pow_one (a : Dim) : a ^ (1 : Int) = a := by
  cases a
  dsimp [HPow.hPow, Dim.pow]
  congr 1 <;> simp

theorem pow_add (a : Dim) (m n : Int) : a ^ (m + n) = (a ^ m) * (a ^ n) := by
  cases a
  change Dim.mk ((m + n) * _) ((m + n) * _) ((m + n) * _) ((m + n) * _) ((m + n) * _) =
         Dim.mk (m * _ + n * _) (m * _ + n * _) (m * _ + n * _) (m * _ + n * _) (m * _ + n * _)
  congr 1 <;> exact Int.add_mul m n _

-- =============================================================================
-- Derived Physical SI Dimensions
-- =============================================================================

def area : Dim := length ^ (2 : Int)
def volume : Dim := length ^ (3 : Int)
def freq : Dim := time ^ (-1 : Int)
def speed : Dim := length / time
def accel : Dim := speed / time
def momentum : Dim := mass * speed
def force : Dim := mass * accel
def energy : Dim := force * length
def power : Dim := energy / time
def pressure : Dim := force / area
def action : Dim := energy * time
def gravConst : Dim := (force * area) / (mass ^ (2 : Int))
def current : Dim := charge / time
def voltage : Dim := energy / charge
def resistance : Dim := voltage / current
def elecField : Dim := force / charge
def magField : Dim := force / (charge * speed)
def elecPerm : Dim := (charge ^ (2 : Int)) / (force * area)
def magPerm : Dim := (force * (time ^ (2 : Int))) / (charge ^ (2 : Int))
def poyntingFlux : Dim := power / area
def boltzmann : Dim := energy / temp

end Dim

-- =============================================================================
-- Dimension-Indexed Quantities `Qty (d : Dim)`
-- =============================================================================

/-- A rational physical quantity statically tagged with its SI dimension `d`. -/
structure Qty (d : Dim) where
  val : Rat
deriving DecidableEq, Repr

namespace Qty

def add {d : Dim} (x y : Qty d) : Qty d := ⟨x.val + y.val⟩
def sub {d : Dim} (x y : Qty d) : Qty d := ⟨x.val - y.val⟩
def neg {d : Dim} (x : Qty d) : Qty d := ⟨-x.val⟩
def smul {d : Dim} (k : Rat) (x : Qty d) : Qty d := ⟨k * x.val⟩
def mul {d1 d2 : Dim} (x : Qty d1) (y : Qty d2) : Qty (d1 * d2) := ⟨x.val * y.val⟩
def div {d1 d2 : Dim} (x : Qty d1) (y : Qty d2) : Qty (d1 / d2) := ⟨x.val / y.val⟩
def castDim {d1 d2 : Dim} (_ : d1 = d2) (x : Qty d1) : Qty d2 := ⟨x.val⟩

theorem add_comm {d : Dim} (x y : Qty d) : add x y = add y x := by
  cases x; cases y
  dsimp [add]
  congr 1
  grind

theorem smul_add {d : Dim} (k : Rat) (x y : Qty d) :
    smul k (add x y) = add (smul k x) (smul k y) := by
  cases x; cases y
  dsimp [smul, add]
  congr 1
  grind

end Qty

-- =============================================================================
-- Machine-Checked SI Dimensional Identities & Negative Refutations
-- =============================================================================

/-- Electromagnetism: `E/c = B`, `ε₀ μ₀ c² = 1`, dimensionless coupling `q² / (ε₀ ħ c)`,
    Poynting flux `(E B) / μ₀`, and Ohm's law `V / R = I`. -/
theorem si_electromagnetism_identities :
    Dim.elecField / Dim.speed = Dim.magField ∧
    Dim.elecPerm * Dim.magPerm * (Dim.speed ^ (2 : Int)) = Dim.one ∧
    (Dim.charge ^ (2 : Int)) / (Dim.elecPerm * Dim.action * Dim.speed) = Dim.one ∧
    (Dim.elecField * Dim.magField) / Dim.magPerm = Dim.poyntingFlux ∧
    Dim.voltage / Dim.resistance = Dim.current := by
  decide

/-- Relativity, quantum & Planck scales: `E = m c²`, `E = ħ ω`, `l_P² = ħ G / c³`, `M_P² = ħ c / G`. -/
theorem si_relativity_quantum_planck :
    Dim.mass * (Dim.speed ^ (2 : Int)) = Dim.energy ∧
    Dim.action * Dim.freq = Dim.energy ∧
    (Dim.action * Dim.gravConst) / (Dim.speed ^ (3 : Int)) = Dim.area ∧
    (Dim.action * Dim.speed) / Dim.gravConst = Dim.mass ^ (2 : Int) ∧
    Dim.boltzmann * Dim.temp = Dim.energy := by
  decide

/-- Negative dimensional refutations: distinct physical dimensions cannot be unified. -/
theorem si_negative_refutations :
    Dim.length * Dim.energy ≠ Dim.action ∧
    Dim.force ≠ Dim.energy ∧
    Dim.elecField ≠ Dim.magField ∧
    Dim.power ≠ Dim.poyntingFlux := by
  decide

-- =============================================================================
-- Constructive `Qty`-Typed Witnesses
-- =============================================================================

/-- Constructive SI-typed Ohm's-law power calculation: `P = V * I` has dimension `Dim.power`. -/
def ohmPower (v : Qty Dim.voltage) (r : Qty Dim.resistance) : Qty Dim.power :=
  let i : Qty Dim.current := Qty.castDim (by decide) (Qty.div v r)
  Qty.castDim (by decide) (Qty.mul v i)

/-- Concrete witness: `V = 12 V`, `R = 4 Ω` yields `P = 36 W` with compile-time type `Qty Dim.power`. -/
theorem witness_ohm_power_36W :
    (ohmPower ⟨12⟩ ⟨4⟩).val = 36 := by
  dsimp [ohmPower, Qty.castDim, Qty.mul, Qty.div]
  have h12 : (12 : Rat) / 4 = 3 := by
    rw [Rat.div_def]
    have h4 : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 4 (by grind)
    calc
      (12 : Rat) * (4 : Rat)⁻¹ = 3 * (4 * (4 : Rat)⁻¹) := by grind
      _ = 3 * 1 := by rw [h4]
      _ = 3 := by grind
  rw [h12]
  grind

end LeanPortfolio.SIDimensions
