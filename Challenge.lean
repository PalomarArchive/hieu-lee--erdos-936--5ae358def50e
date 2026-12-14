/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted for the comparison of the four statements of Erdős Problem 936.
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 936

For each of the four sequences below, every sufficiently late term has a prime
divisor of multiplicity one. These are the questions at https://www.erdosproblems.com/936
in the form used by [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14/FormalConjectures/ErdosProblems/936.lean).
-/

@[expose] public section

namespace Nat

/-- Each prime divisor occurs to exponent at least k. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- A powerful number is 2-full. This definition includes 0 and 1. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

open Filter Nat

namespace Erdos936

/-- Only finitely many indices give a powerful term. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- Only finitely many $n$ have $2^n+1$ powerful. -/
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

/-- Only finitely many $n$ have $2^n-1$ powerful. -/
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/-- Only finitely many $n$ have $n!+1$ powerful. -/
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) := by
  sorry

/-- Only finitely many $n$ have $n!-1$ powerful. -/
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) := by
  sorry

end Erdos936
