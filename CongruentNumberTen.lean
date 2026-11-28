/-
Copyright 2026 Euler's Mules.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

/-!
# 10 is not a congruent number

There is no right triangle with rational sides and area 10. Equivalently, the
elliptic curve `y² = x³ - 100x` has Mordell–Weil rank 0 over `ℚ`, and its
rational points are exactly `{O, (0,0), (10,0), (-10,0)}`. The same holds with
10 replaced by `10 k²` for any nonzero rational `k`.

The proof is a classical 2-descent in Fermat's style, formalised by the Euler's
Mules team.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/

namespace CongruentNumberTen

lemma pos_sq_of_coprime {a b c : ℤ} (h : Int.gcd a b = 1) (heq : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0 : ℤ, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_gcd_eq_one h heq
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma coprime_diff_sq_mul {p q : ℤ} (h : IsCoprime p q) : IsCoprime (p ^ 2 - q ^ 2) (p * q) := by
  apply IsCoprime.mul_right
  · have : IsCoprime (-q ^ 2) p := (h.symm.pow_left).neg_left
    have := this.add_mul_left_left p
    rw [show p ^ 2 - q ^ 2 = -q ^ 2 + p * p by ring]; exact this
  · have : IsCoprime (p ^ 2) q := h.pow_left
    have := this.add_mul_left_left (-q)
    rw [show p ^ 2 - q ^ 2 = p ^ 2 + q * -q by ring]; exact this

lemma dvd_of_zmod {n : ℕ} {x : ℤ} (h : (x : ZMod n) = 0) : (n : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp h

lemma not_prime_dvd_both {r s : ℤ} {p : ℤ} (h : Int.gcd r s = 1) (hp : 1 < p) (hr : p ∣ r)
    (hs : p ∣ s) : False := by
  have := (Int.isCoprime_iff_gcd_eq_one.mpr h).isUnit_of_dvd' hr hs
  rw [Int.isUnit_iff] at this; omega

lemma split1 {X Y c : ℤ} (h : IsCoprime X Y) (heq : X * Y = c ^ 2) (hX : 0 < X) (hY : 0 < Y) :
    ∃ α γ, X = α ^ 2 ∧ Y = γ ^ 2 := by
  obtain ⟨α, hα⟩ := pos_sq_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp h) heq hX
  obtain ⟨γ, hγ⟩ := pos_sq_of_coprime (Int.isCoprime_iff_gcd_eq_one.mp h.symm)
    (by rw [mul_comm]; exact heq) hY
  exact ⟨α, γ, hα, hγ⟩

lemma isCoprime_sub_add {r s : ℤ} (h : IsCoprime r s) (hodd : (r + s) % 2 = 1) :
    IsCoprime (r - s) (r + s) := by
  have h2 : IsCoprime (r + s) 2 := by
    obtain ⟨k, hk⟩ : ∃ k, r + s = 2 * k + 1 := ⟨(r + s) / 2, by omega⟩
    exact ⟨1, -k, by rw [hk]; ring⟩
  have hr : IsCoprime (r + s) r := by
    have := (h.symm).add_mul_left_left 1
    rw [show s + r * 1 = r + s by ring] at this; exact this
  have h2r : IsCoprime (r + s) (2 * r) := h2.mul_right hr
  have := h2r.add_mul_left_right (-1)
  rw [show 2 * r + (r + s) * -1 = r - s by ring] at this
  exact this.symm

theorem m2 : ∀ x y : ZMod 2, x ^ 2 = y ^ 2 → x + y = 0 := by decide


section
variable {p : ℕ} [hp : Fact p.Prime]

/-- Coprime positive `X Y` with `X Y = p c²`. -/
lemma splitp {X Y c : ℤ} (h : IsCoprime X Y) (heq : X * Y = p * c ^ 2) (hX : 0 < X) (hY : 0 < Y) :
    (∃ α γ, X = α ^ 2 ∧ Y = p * γ ^ 2) ∨ (∃ α γ, X = p * α ^ 2 ∧ Y = γ ^ 2) := by
  have h3 : (p : ℤ) ∣ X * Y := ⟨c ^ 2, heq⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  rcases Int.Prime.dvd_mul' hp.out h3 with ⟨X', rfl⟩ | ⟨Y', rfl⟩
  · right
    have hc : IsCoprime X' Y := h.of_mul_left_right
    have e : X' * Y = c ^ 2 := by
      have : (p : ℤ) * (X' * Y) = p * c ^ 2 := by linear_combination heq
      exact mul_left_cancel₀ hp0.ne' this
    have hX' : 0 < X' := pos_of_mul_pos_right hX hp0.le
    obtain ⟨α, γ, hα, hγ⟩ := split1 hc e hX' hY
    exact ⟨α, γ, by rw [hα], hγ⟩
  · left
    have hc : IsCoprime X Y' := h.of_mul_right_right
    have e : X * Y' = c ^ 2 := by
      have : (p : ℤ) * (X * Y') = p * c ^ 2 := by linear_combination heq
      exact mul_left_cancel₀ hp0.ne' this
    have hY' : 0 < Y' := pos_of_mul_pos_right hY hp0.le
    obtain ⟨α, γ, hα, hγ⟩ := split1 hc e hX hY'
    exact ⟨α, γ, hα, by rw [hγ]⟩

lemma dvd_sq_of {x : ℤ} (h : ((x : ℤ) : ZMod p) = 0) : (p : ℤ) ∣ x ^ 2 :=
  (dvd_of_zmod h).trans (dvd_pow_self x two_ne_zero)

end

/- ## Congruent number `n = 10`: a 2-descent in Fermat's style

If `a² ± 10c²` are both squares (`c ≠ 0`, `gcd(a,c)=1`), then `a` is odd and with
`P = (b+d)/2`, `Q = (b-d)/2` we get a primitive Pythagorean triple `P² + Q² = a²` with
`PQ = 5c²`. Writing `P = r²-s²`, `Q = 2rs`, the four pairwise coprime factors
`r, s, r-s, r+s` have product `10·□`; of the 8 ways to distribute the `2` and the `5`,
six die mod 5 (2 and -2 are non-residues), one dies mod 8, and the last one
(`r = α²`, `s = 10β²`) gives a strictly smaller solution `α² ± 10β² = □`. -/

theorem t16 : ∀ A C : ZMod 16, (∃ B : ZMod 16, A ^ 2 + 10 * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - 10 * C ^ 2 = D ^ 2) → ¬ (8 * A = 0 ∧ 8 * C = 0) → 8 * A ≠ 0 := by
  decide
theorem t5a : ∀ x y : ZMod 5, x ^ 2 = 2 * y ^ 2 → x = 0 ∧ y = 0 := by decide
theorem t5b : ∀ x y : ZMod 5, x ^ 2 + 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
theorem t8 : ∀ a b g d : ZMod 8, 4 * b ≠ 0 → 10 * a ^ 2 + b ^ 2 = g ^ 2 →
    10 * a ^ 2 - b ^ 2 = d ^ 2 → False := by decide

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma split5 {X Y c : ℤ} (h : IsCoprime X Y) (heq : X * Y = 5 * c ^ 2) (hX : 0 < X) (hY : 0 < Y) :
    (∃ α γ, X = α ^ 2 ∧ Y = 5 * γ ^ 2) ∨ (∃ α γ, X = 5 * α ^ 2 ∧ Y = γ ^ 2) := by
  have := splitp (p := 5) h (by push_cast; exact heq) hX hY
  push_cast at this; exact this

lemma z5 {x : ℤ} (h : ((x : ℤ) : ZMod 5) = 0) : (5 : ℤ) ∣ x ^ 2 := by
  have := dvd_sq_of (p := 5) h; push_cast at this; exact this

lemma cast5 {x y : ℤ} (h : x = y) : ((x : ℤ) : ZMod 5) = (y : ZMod 5) := by rw [h]

/-- Descent step for `n = 10`. -/
lemma step10 {a : ℕ} {P Q c : ℤ} (hc : c ≠ 0) (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = 5 * c ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + 10 * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - 10 * c' ^ 2 = d' ^ 2 := by
  have ha0 : (0 : ℤ) < a := by
    have : (0 : ℤ) < (a : ℤ) ^ 2 := by rw [← ha]; positivity
    rcases (Nat.cast_nonneg a : (0:ℤ) ≤ a).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  have ht : PythagoreanTriple P Q a := by unfold PythagoreanTriple; linear_combination ha
  obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ := ht.coprime_classification' hPQ hPodd ha0
  have hrs : 0 < r * s := by rw [h2] at hQ; linarith
  have hr : 0 < r := lt_of_le_of_ne h6 (by rintro rfl; simp at hrs)
  have hs : 0 < s := pos_of_mul_pos_right hrs hr.le
  have hPpos : 0 < (r - s) * (r + s) := by rw [h1] at hP; nlinarith
  have hcop : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have hrms : 0 < r - s := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ r + s); linarith
  have hodd : (r + s) % 2 = 1 := by omega
  have hsa : IsCoprime (r - s) (r + s) := isCoprime_sub_add hcop hodd
  have hPrs : IsCoprime (r * s) P := by rw [h1]; exact (coprime_diff_sq_mul hcop).symm
  -- c is even
  have hc2 : (2 : ℤ) ∣ c := by
    have : (2 : ℤ) ∣ 5 * c ^ 2 := ⟨P * r * s, by rw [← hprod, h2]; ring⟩
    rcases Int.Prime.dvd_mul' (p := 2) Nat.prime_two (by exact_mod_cast this) with h | h
    · norm_num at h
    · exact Int.Prime.dvd_pow' (p := 2) Nat.prime_two (by exact_mod_cast h)
  obtain ⟨c₁, rfl⟩ := hc2
  have hc₁ : c₁ ≠ 0 := by rintro rfl; simp at hc
  have hkey : P * (r * s) = 10 * c₁ ^ 2 := by rw [h2] at hprod; linarith
  have hP' : P = (r - s) * (r + s) := by rw [h1]; ring
  have h5' : (5 : ℤ) ∣ r → (5 : ℤ) ∣ s → False :=
    fun hr5 hs5 => not_prime_dvd_both h4 (by norm_num) hr5 hs5
  rcases h5 with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩
  · -- r even, s odd
    obtain ⟨r', rfl⟩ : (2 : ℤ) ∣ r := by omega
    have hr' : 0 < r' := by linarith
    have hcop' : IsCoprime r' s := hcop.of_mul_left_right
    have hk : (r' * s) * P = 5 * c₁ ^ 2 := by linarith
    have hX : IsCoprime (r' * s) P := by
      have := hPrs; rw [show 2 * r' * s = 2 * (r' * s) by ring] at this
      exact this.of_mul_left_right
    exfalso
    rcases split5 hX hk (by positivity) hP with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · -- r' s = □, P = 5□: r' = α², s = β²
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop' he hr' hs
      rw [hP'] at hf
      rcases split5 hsa hf hrms (by linarith) with ⟨δ, γ, hδ, hγ⟩ | ⟨δ, γ, hδ, hγ⟩
      · -- 2α² + β² = 5γ²
        have e1 := cast5 (show β ^ 2 + 2 * α ^ 2 = 5 * γ ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at e1
        obtain ⟨hB, hA⟩ := t5b _ _ e1
        exact h5' (by rw [hα]; exact (z5 hA).mul_left 2) (by rw [hβ]; exact z5 hB)
      · -- 2α² - β² = 5δ²
        have e1 := cast5 (show β ^ 2 + 5 * δ ^ 2 = 2 * α ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, add_zero] at e1
        obtain ⟨hB, hA⟩ := t5a _ _ e1
        exact h5' (by rw [hα]; exact (z5 hA).mul_left 2) (by rw [hβ]; exact z5 hB)
    · -- r' s = 5□, P = □
      rw [hP'] at hf
      obtain ⟨δ, γ, hδ, hγ⟩ := split1 hsa hf hrms (by linarith)
      rcases split5 hcop' he hr' hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · -- r = 2α², s = 5β²: 2α² - 5β² = δ²
        have e1 := cast5 (show δ ^ 2 + 5 * β ^ 2 = 2 * α ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, add_zero] at e1
        obtain ⟨-, hA⟩ := t5a _ _ e1
        exact h5' (by rw [hα]; exact (z5 hA).mul_left 2) (by rw [hβ]; exact dvd_mul_right _ _)
      · -- r = 10α², s = β² (s odd): impossible mod 8
        have hb : ¬ (2 : ℤ) ∣ β := by
          rintro ⟨k, rfl⟩; rw [hβ, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring] at hs2; omega
        apply t8 ((α : ℤ) : ZMod 8) ((β : ℤ) : ZMod 8) ((γ : ℤ) : ZMod 8) ((δ : ℤ) : ZMod 8)
        · intro h0
          have : (8 : ℤ) ∣ 4 * β := dvd_of_zmod (by push_cast; exact h0)
          exact hb (by omega)
        · have : ((10 * α ^ 2 + β ^ 2 : ℤ) : ZMod 8) = ((γ ^ 2 : ℤ) : ZMod 8) := by
            congr 1; rw [← hβ, ← hγ]; linarith
          push_cast at this; exact this
        · have : ((10 * α ^ 2 - β ^ 2 : ℤ) : ZMod 8) = ((δ ^ 2 : ℤ) : ZMod 8) := by
            congr 1; rw [← hβ, ← hδ]; linarith
          push_cast at this; exact this
  · -- r odd, s even
    obtain ⟨s', rfl⟩ : (2 : ℤ) ∣ s := by omega
    have hs' : 0 < s' := by linarith
    have hcop' : IsCoprime r s' := hcop.of_mul_right_right
    have hk : (r * s') * P = 5 * c₁ ^ 2 := by linarith
    have hX : IsCoprime (r * s') P := by
      have := hPrs; rw [show r * (2 * s') = 2 * (r * s') by ring] at this
      exact this.of_mul_left_right
    rcases split5 hX hk (by positivity) hP with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · -- r s' = □, P = 5□: r = α², s = 2β²
      exfalso
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop' he hr hs'
      rw [hP'] at hf
      rcases split5 hsa hf hrms (by linarith) with ⟨δ, γ, hδ, hγ⟩ | ⟨δ, γ, hδ, hγ⟩
      · -- α² + 2β² = 5γ²
        have e1 := cast5 (show α ^ 2 + 2 * β ^ 2 = 5 * γ ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at e1
        obtain ⟨hA, hB⟩ := t5b _ _ e1
        exact h5' (by rw [hα]; exact z5 hA) (by rw [hβ]; exact (z5 hB).mul_left 2)
      · -- α² - 2β² = 5δ²
        have e1 := cast5 (show α ^ 2 = 2 * β ^ 2 + 5 * δ ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, add_zero] at e1
        obtain ⟨hA, hB⟩ := t5a _ _ e1
        exact h5' (by rw [hα]; exact z5 hA) (by rw [hβ]; exact (z5 hB).mul_left 2)
    · -- r s' = 5□, P = □
      rw [hP'] at hf
      obtain ⟨δ, γ, hδ, hγ⟩ := split1 hsa hf hrms (by linarith)
      rcases split5 hcop' he hr hs' with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · -- r = α², s = 10β²: smaller solution
        refine ⟨α.natAbs, β, γ, δ, ?_, ?_, ?_, ?_⟩
        · have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
          have h0' : r ≤ r ^ 2 := Int.le_self_sq r
          have hs2 : 0 < (2 * s') ^ 2 := by positivity
          have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
          have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
          exact_mod_cast this
        · rintro rfl; simp at hβ; omega
        · rw [Int.natAbs_sq, ← hα]; linarith
        · rw [Int.natAbs_sq, ← hα]; linarith
      · -- r = 5α², s = 2β²: 5α² - 2β² = δ²
        exfalso
        have e1 := cast5 (show δ ^ 2 + 2 * β ^ 2 = 5 * α ^ 2 by rw [← hα, ← hβ]; linarith)
        push_cast at e1; rw [show (5 : ZMod 5) = 0 from rfl, zero_mul] at e1
        obtain ⟨-, hB⟩ := t5b _ _ e1
        exact h5' (by rw [hα]; exact dvd_mul_right _ _) (by rw [hβ]; exact (z5 hB).mul_left 2)

lemma stepAny10 {a : ℕ} {P Q c : ℤ} (hc : c ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = 5 * c ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + 10 * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - 10 * c' ^ 2 = d' ^ 2 := by
  have hpos : 0 < P * Q := by rw [hprod]; positivity
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact step10 hc hP hQ h hPQ ha hprod
    · exact step10 (c := c) hc hQ hP h (by rw [Int.gcd_comm]; exact hPQ) (by linarith)
        (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact step10 (c := c) hc (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact step10 (c := c) hc (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

/-- **Descent for `n = 10`**: there are no integers with `c ≠ 0` such that `a² + 10 c²` and
`a² - 10 c²` are both squares. -/
theorem ten_descent : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
    (a : ℤ) ^ 2 + 10 * c ^ 2 = b ^ 2 → (a : ℤ) ^ 2 - 10 * c ^ 2 = d ^ 2 → False := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro c b d hc hb hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < (10 : ℤ) * c ^ 2 := by positivity
    push_cast at hd; nlinarith [sq_nonneg d]
  by_cases hg : Int.gcd (a : ℤ) c = 1
  swap
  · obtain ⟨q, hq, hqa, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    simp only [Int.natAbs_natCast] at hqa
    obtain ⟨a1, rfl⟩ := hqa
    obtain ⟨c1, rfl⟩ := Int.natCast_dvd.mpr hqc
    have hb2 : (q : ℤ) ^ 2 ∣ b ^ 2 := by
      rw [← hb]; exact ⟨a1 ^ 2 + 10 * c1 ^ 2, by push_cast; ring⟩
    have hd2 : (q : ℤ) ^ 2 ∣ d ^ 2 := by
      rw [← hd]; exact ⟨a1 ^ 2 - 10 * c1 ^ 2, by push_cast; ring⟩
    obtain ⟨b1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hb2
    obtain ⟨d1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd2
    have ha1 : a1 < q * a1 := by
      have : a1 ≠ 0 := by rintro rfl; simp at ha0
      have := hq.one_lt
      nlinarith [Nat.pos_of_ne_zero ‹a1 ≠ 0›]
    have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 := by have := hq.pos; positivity
    apply IH a1 ha1 c1 b1 d1 (by rintro rfl; simp at hc)
    · have : (q : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 + 10 * c1 ^ 2) = (q : ℤ) ^ 2 * b1 ^ 2 := by
        push_cast at hb; linear_combination hb
      exact mul_left_cancel₀ hq2.ne' this
    · have : (q : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 - 10 * c1 ^ 2) = (q : ℤ) ^ 2 * d1 ^ 2 := by
        push_cast at hd; linear_combination hd
      exact mul_left_cancel₀ hq2.ne' this
  have hA := t16 ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16)
    ⟨(b : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hb⟩
    ⟨(d : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hd⟩
    (by
      rintro ⟨h1, h2⟩
      have e1 : (16 : ℤ) ∣ 8 * (a : ℤ) := dvd_of_zmod (by push_cast; exact h1)
      have e2 : (16 : ℤ) ∣ 8 * c := dvd_of_zmod (by push_cast; exact h2)
      exact not_prime_dvd_both hg (by norm_num : (1 : ℤ) < 2) (by omega) (by omega))
  have ha_odd : ¬ (2 : ℤ) ∣ (a : ℤ) := by
    intro h2
    apply hA
    have : (16 : ℤ) ∣ 8 * (a : ℤ) := by omega
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (8 * (a : ℤ)) 16).mpr this
    push_cast at this; exact this
  have hbd : (2 : ℤ) ∣ b + d := by
    apply dvd_of_zmod (n := 2)
    have e : ((b : ℤ) : ZMod 2) ^ 2 = ((d : ℤ) : ZMod 2) ^ 2 := by
      have : ((b ^ 2 : ℤ) : ZMod 2) = ((d ^ 2 + 2 * (10 * c ^ 2) : ℤ) : ZMod 2) := by
        congr 1; linear_combination -hb + hd
      push_cast at this
      rw [this, show (2 : ZMod 2) = 0 from rfl]; ring
    push_cast; exact m2 _ _ e
  obtain ⟨P, hP⟩ := hbd
  set Q := b - P with hQ
  have hsum : P ^ 2 + Q ^ 2 = (a : ℤ) ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hprod : P * Q = 5 * c ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hPQ : Int.gcd P Q = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqP, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hP' : (q : ℤ) ∣ P := Int.natCast_dvd.mpr hqP
    have hQ' : (q : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
    have hqa : (q : ℤ) ∣ (a : ℤ) := by
      apply Int.Prime.dvd_pow' (k := 2) hq
      rw [← hsum]; exact dvd_add (dvd_pow hP' two_ne_zero) (dvd_pow hQ' two_ne_zero)
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
    have h6 : (q : ℤ) ∣ 5 * c ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hP' Q
    rcases Int.Prime.dvd_mul' hq h6 with h5 | hc'
    · have : q ∣ 5 := by exact_mod_cast h5
      have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp this
      subst hq5
      have hbq : (5 : ℤ) ∣ b := by
        have : b = P + Q := by rw [hQ]; ring
        rw [this]; exact dvd_add (by exact_mod_cast hP') (by exact_mod_cast hQ')
      have h9 : (5 : ℤ) * 5 ∣ 5 * (2 * c ^ 2) := by
        have e : (5 : ℤ) * (2 * c ^ 2) = b ^ 2 - (a : ℤ) ^ 2 := by linarith
        rw [e]
        obtain ⟨u, hu⟩ := hbq
        obtain ⟨v, hv⟩ := hqa
        exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; push_cast; ring⟩
      have h10 : (5 : ℤ) ∣ 2 * c ^ 2 := (mul_dvd_mul_iff_left (by norm_num)).mp h9
      rcases Int.Prime.dvd_mul' (p := 5) (by norm_num) (by exact_mod_cast h10) with h2 | h2
      · norm_num at h2
      · exact not_prime_dvd_both hg (by norm_num : (1 : ℤ) < 5) (by exact_mod_cast hqa)
          (Int.Prime.dvd_pow' (p := 5) (by norm_num) (by exact_mod_cast h2))
    · have hqc : (q : ℤ) ∣ c := Int.Prime.dvd_pow' hq hc'
      exact not_prime_dvd_both hg hq1 hqa hqc
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAny10 hc hPQ hsum hprod
  exact IH a' hlt c' b' d' hc' hb' hd'



open WeierstrassCurve

/-- If every affine rational point lies in a finite set, `W(ℚ)` is finite. -/
lemma finite_point_of_subset (W : Affine ℚ) (S : Set (ℚ × ℚ)) (hS : S.Finite)
    (h : ∀ x y, W.Equation x y → (x, y) ∈ S) : Finite W.Point := by
  have := hS.to_subtype
  let f : W.Point → Option S := fun P => match P with
    | .zero => none
    | .some x y hxy => some ⟨(x, y), h x y hxy.1⟩
  refine Finite.of_injective f ?_
  intro P Q hPQ
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩ <;> simp_all [f]

/-- A finite Mordell–Weil group has rank `0`. -/
lemma finrank_eq_zero_of_finite (W : Affine ℚ) [Finite W.Point] :
    Module.finrank ℤ W.Point = 0 :=
  Module.finrank_eq_zero_of_rank_eq_zero (by
    rw [rank_eq_zero_iff]
    intro P
    refine ⟨(Nat.card W.Point : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [natCast_zsmul]
    exact card_nsmul_eq_zero')

def cong (n : ℚ) : Affine ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -n ^ 2
  a₆ := 0

lemma equation_cong {n x y : ℚ} : (cong n).Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [Affine.equation_iff]; simp only [cong]; constructor <;> intro h <;> linarith

instance (n : ℚ) [NeZero n] : (cong n).IsElliptic where
  isUnit := by
    rw [isUnit_iff_ne_zero]
    have hn : n ≠ 0 := NeZero.ne n
    simp only [cong, Δ, b₂, b₄, b₆, b₈]
    ring_nf
    positivity

/-- Scaling `(x, y) ↦ (x / k², y / k³)` maps `E_n` to `E_{n/k²}`. -/
lemma cong_scale {n k x y : ℚ} (hk : k ≠ 0) (h : (cong n).Equation x y) :
    (cong (n / k ^ 2)).Equation (x / k ^ 2) (y / k ^ 3) := by
  rw [equation_cong] at *
  field_simp
  linear_combination h

lemma finite_cong_of {n : ℚ} (hy : ∀ x y, (cong n).Equation x y → y = 0) :
    Finite (cong n).Point :=
  finite_point_of_subset (cong n) {(0, 0), (n, 0), (-n, 0)} (by simp) (by
    intro x y h
    have hy0 := hy x y h
    rw [equation_cong, hy0] at h
    have : x * (x - n) * (x + n) = 0 := by linear_combination -h
    subst hy0
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · simp [h2]
      · simp [show x = n by linarith]
    · simp [show x = -n by linarith])


lemma point_of_congruent {n : ℕ} (hn : n ≠ 0) (h : CongruentNumber.congruentNumber n) :
    ∃ x y : ℚ, (cong n).Equation x y ∧ y ≠ 0 := by
  obtain ⟨a, b, c, hpyth, harea⟩ := h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hab : a * b = 2 * n := by rw [harea]; ring
  have ha : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hac : a + c ≠ 0 := by
    intro h0
    have : c = -a := by linarith
    subst this
    apply hb; nlinarith [sq_nonneg b]
  refine ⟨n * (a + c) / b, 2 * n ^ 2 * (a + c) / b ^ 2, ?_, ?_⟩
  · rw [equation_cong]
    field_simp
    have hc : c ^ 2 = a ^ 2 + b ^ 2 := hpyth.symm
    linear_combination (-2 * a - 2 * c) * hab + (-b) * hc
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn')) hac)
      (pow_ne_zero 2 hb)


/- ### `n = 10`: `y² = x³ - 100x` has rank 0 -/

lemma no_rat_ten {U V W : ℚ} (hV : U ^ 2 + 10 = V ^ 2) (hW : U ^ 2 - 10 = W ^ 2) : False := by
  have hU0 : (U.den : ℤ) ≠ 0 := by exact_mod_cast U.den_ne_zero
  have hV0 : (V.den : ℤ) ≠ 0 := by exact_mod_cast V.den_ne_zero
  have hW0 : (W.den : ℤ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  apply ten_descent (U.num * V.den * W.den).natAbs (U.den * V.den * W.den)
    (V.num * U.den * W.den) (W.num * U.den * V.den) (mul_ne_zero (mul_ne_zero hU0 hV0) hW0)
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 + 10 * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((V.num * U.den * W.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num V]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hV
    exact_mod_cast key
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 - 10 * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((W.num * U.den * V.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num W]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hW
    exact_mod_cast key

lemma y_eq_zero_cong_ten {x y : ℚ} (h : (cong 10).Equation x y) : y = 0 := by
  rw [equation_cong] at h
  by_contra hy
  apply no_rat_ten (U := (x ^ 2 + 100) / (2 * y)) (V := (x ^ 2 + 20 * x - 100) / (2 * y))
    (W := (x ^ 2 - 20 * x - 100) / (2 * y))
  · field_simp
    linear_combination (40 : ℚ) * h
  · field_simp
    linear_combination (-40 : ℚ) * h

/-- **Full rational point list for `y² = x³ - 100x`**: the affine points are exactly
`(0,0)`, `(10,0)`, `(-10,0)`; with `O` this is `E(ℚ) ≅ (ℤ/2)²`. -/
theorem points_cong_ten {x y : ℚ} :
    (cong 10).Equation x y ↔ (x, y) ∈ ({(0, 0), (10, 0), (-10, 0)} : Set (ℚ × ℚ)) := by
  constructor
  · intro h
    have hy0 := y_eq_zero_cong_ten h
    rw [equation_cong, hy0] at h
    have : x * (x - 10) * (x + 10) = 0 := by linear_combination -h
    subst hy0
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · simp [h2]
      · simp [show x = 10 by linarith]
    · simp [show x = -10 by linarith]
  · rintro (h | h | h) <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> rw [equation_cong] <;> norm_num

lemma y_eq_zero_cong_ten_sq {k x y : ℚ} (hk : k ≠ 0) (h : (cong (10 * k ^ 2)).Equation x y) :
    y = 0 := by
  have := y_eq_zero_cong_ten (by
    have h' := cong_scale hk h
    rwa [mul_div_assoc, div_self (pow_ne_zero 2 hk), mul_one] at h')
  exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hk)

/-- **Rank 0 for `n = 10k²`**: `E(ℚ) = {O, (0,0), (±10k², 0)}`. -/
theorem rank_cong_ten_sq {k : ℚ} (hk : k ≠ 0) :
    Module.finrank ℤ (cong (10 * k ^ 2)).Point = 0 :=
  have := finite_cong_of (fun _ _ h => y_eq_zero_cong_ten_sq hk h)
  finrank_eq_zero_of_finite _

theorem rank_cong_ten : Module.finrank ℤ (cong 10).Point = 0 := by
  have h := rank_cong_ten_sq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

/-- **`10k²` is not a congruent number**; `k = 1`: `10` is not a congruent number. -/
theorem not_congruentNumber_10_mul_sq {k : ℕ} (hk : k ≠ 0) :
    ¬ CongruentNumber.congruentNumber (10 * k ^ 2) := by
  intro h
  obtain ⟨x, y, hxy, hy⟩ := point_of_congruent (by positivity) h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  exact hy (y_eq_zero_cong_ten_sq hk' (by push_cast at hxy; exact hxy))

theorem not_congruentNumber_10 : ¬ CongruentNumber.congruentNumber 10 := by
  simpa using not_congruentNumber_10_mul_sq (k := 1) one_ne_zero

end CongruentNumberTen
