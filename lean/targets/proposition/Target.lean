import Mathlib

/-- The three cyclic rotations of 123, tested with the stack top first. -/
def zhanBieForbidden (x a b : ℕ) : Bool :=
  decide (x < a ∧ a < b ∨ b < x ∧ x < a ∨ a < b ∧ b < x)

/-- Emit the forced pops and return the remaining stack. -/
def zhanBieDrain (x : ℕ) : List ℕ → List ℕ × List ℕ
  | a :: b :: stack =>
      if zhanBieForbidden x a b then
        let rest := zhanBieDrain x (b :: stack)
        (a :: rest.1, rest.2)
      else
        ([], a :: b :: stack)
  | stack => ([], stack)

/-- Read the input left to right and flush the stack from the top. -/
def zhanBieProcess : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
      let step := zhanBieDrain x stack
      step.1 ++ zhanBieProcess input (x :: step.2)

def zhanBieCyclicStackSort (input : List ℕ) : List ℕ :=
  zhanBieProcess input []

/-- The increasing lower half followed by the decreasing upper half. -/
def zhanBieOutput (n : ℕ) : List ℕ :=
  List.range' 1 (n / 2) ++ (List.range' (n / 2 + 1) (n - n / 2)).reverse

def zhanBieFibre (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).permutations.filter fun input =>
    decide (zhanBieCyclicStackSort input = zhanBieOutput n)

/-- Conjecture 3 for size 2m and Conjecture 4 for size 2m + 1. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (zhanBieFibre (2 * m)).length = 1 ∧
    (zhanBieFibre (2 * m + 1)).length = m + 1
