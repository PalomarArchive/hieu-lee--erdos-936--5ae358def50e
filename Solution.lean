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
import LegendreConjecture.CheckedAbc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Powerful neighbors of powers of two and factorials

The integer abc estimate at exponent 4/3 gives a single growth obstruction
for either neighbor. The factorial case is related to Cushing and Pascoe,
[Powerful numbers and the ABC-conjecture](https://arxiv.org/abs/1611.01192), Theorem 4.1.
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

open LegendreConjecture

private def rad (m : ℕ) := m.primeFactors.prod id

private theorem powerful_rad {y : ℕ} (hy : 0 < y) (hp : y.Powerful) :
    rad y ^ 2 ≤ y := by
  apply Nat.le_of_dvd hy
  unfold rad
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ (fun p h => hp p h)
  intro p hp' q hq' hne
  exact Nat.coprime_iff_isRelPrime.mp
    (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hq')).mpr hne).pow 2 2)

/-- For consecutive x and y with larger term c, the abc estimate controls x
by its radical alone if y is powerful. -/
private theorem bound_of_powerful_neighbor {K x y c : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x.Coprime y)
    (hxc : x ≤ c) (hyc : y ≤ c)
    (h : c ^ 3 ≤ K * rad (x * y) ^ 4) (hp : y.Powerful) :
    x ≤ K * rad x ^ 4 := by
  have hr : rad (x * y) = rad x * rad y := by
    unfold rad
    rw [primeFactors_mul hx.ne' hy.ne', Finset.prod_union hxy.disjoint_primeFactors]
  apply hxc.trans
  apply Nat.le_of_mul_le_mul_right _ (show 0 < c ^ 2 from pow_pos (hy.trans_le hyc) _)
  calc
    c * c ^ 2 = c ^ 3 := by ring
    _ ≤ K * rad (x * y) ^ 4 := h
    _ = K * rad x ^ 4 * (rad y ^ 2) ^ 2 := by rw [hr]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((powerful_rad hy hp).trans hyc) _)

private theorem neighbors (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, 1 < f n)
    (hg : ∀ K : ℕ, ∀ᶠ n in atTop, K * rad (f n) ^ 4 < f n) :
    EventuallyNotPowerful (fun n => f n + 1) ∧ EventuallyNotPowerful (fun n => f n - 1) := by
  obtain ⟨K, hK⟩ := abc_integer_bound Checked.classicalAbc 3 (by decide)
  constructor
  · filter_upwards [hf, hg K] with n hn hk
    intro hp
    apply hk.not_ge
    exact bound_of_powerful_neighbor
      (y := f n + 1) (by omega) (by omega) (by simp) (Nat.le_succ (f n)) le_rfl
      (by simpa [rad] using hK (f n) 1 (f n + 1) (by omega) (by decide) rfl (by simp)) hp
  · filter_upwards [hf, hg K] with n hn hk
    intro hp
    apply hk.not_ge
    have he : f n - 1 + 1 = f n := by omega
    have cop : (f n).Coprime (f n - 1) := by
      conv => lhs; rw [← he]
      simp
    exact bound_of_powerful_neighbor
      (by omega) (by omega) cop le_rfl (Nat.sub_le _ _)
      (by simpa [rad, mul_comm] using hK (f n - 1) 1 (f n) (by omega) (by decide) he (by simp)) hp

private theorem powers :
    EventuallyNotPowerful (2 ^ · + 1) ∧ EventuallyNotPowerful (2 ^ · - 1) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply neighbors (fun n => 2 ^ n) (ht.eventually (eventually_gt_atTop 1))
  intro K
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop (K * 2 ^ 4))]
    with n hn h
  have he : rad (2 ^ n) = 2 := by
    unfold rad
    rw [Nat.primeFactors_prime_pow hn.ne' Nat.prime_two, Finset.prod_singleton]
    rfl
  rw [he]
  exact h

private theorem factorials :
    EventuallyNotPowerful (·! + 1) ∧ EventuallyNotPowerful (·! - 1) := by
  apply neighbors Nat.factorial
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact hn.trans_le (Nat.self_le_factorial n)
  intro K
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (K : ℝ) (4 ^ 4) 0
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  have hr : rad (n !) ≤ 4 ^ n := by
    have he : (n !).primeFactors = Nat.primesLE n := by
      ext p
      rw [Nat.mem_primeFactors, Nat.mem_primesLE]
      exact ⟨fun h => ⟨(Nat.Prime.dvd_factorial h.1).mp h.2.1, h.1⟩,
        fun h => ⟨h.2, (Nat.Prime.dvd_factorial h.2).mpr h.1, (Nat.factorial_pos _).ne'⟩⟩
    unfold rad
    rw [he]
    exact primorial_le_four_pow n
  refine lt_of_le_of_lt (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hr 4)) ?_
  rw [Nat.sub_zero, div_lt_iff₀ (by positivity), one_mul, ← pow_mul, mul_comm 4 n,
    pow_mul] at hn
  exact_mod_cast hn

/-- Only finitely many $n$ have $2^n+1$ powerful. -/
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := powers.1

/-- Only finitely many $n$ have $2^n-1$ powerful. -/
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) := powers.2

/-- Only finitely many $n$ have $n!+1$ powerful. -/
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) := factorials.1

/-- Only finitely many $n$ have $n!-1$ powerful. -/
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) := factorials.2

end Erdos936
