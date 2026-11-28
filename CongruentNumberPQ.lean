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
# `pq` is not a congruent number for distinct primes `p ≡ q ≡ 3 (mod 8)`

If `p` and `q` are distinct primes with `p ≡ q ≡ 3 (mod 8)`, then `pq` is not
a congruent number: there is no right triangle with rational sides and area
`pq`. The same holds for every multiple `pq k²` (`k ≠ 0`). Equivalently, the
curve `y² = x³ - (pq k²)² x` has Mordell–Weil rank 0 over `ℚ`. This is
Genocchi's two-prime case.

The proof is a classical 2-descent in Fermat's style, formalised by the
Euler's Mules team. For such primes, `-1` and `2` are quadratic non-residues,
and `pq ≡ 1` or `9` (mod 16). If `a² ± pq c²` are both squares and `c ≠ 0`,
one obtains a primitive Pythagorean triple whose factors `r`, `s`, `r-s` and
`r+s` have product `pq·□`. Every way of distributing the two primes dies
except `r = α²`, `s = pq β²`, which produces a strictly smaller solution.
The dying cases use that `2` is a non-residue, or quadratic reciprocity.

*References:*
- A. Genocchi (1855); see L. E. Dickson, *History of the Theory of Numbers*, Vol. II, Ch. XVI
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/

namespace MarloweGeno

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

set_option maxRecDepth 10000 in
theorem m16 : ∀ Pm A C : ZMod 16, (Pm = 3 ∨ Pm = 11) →
    (∃ B : ZMod 16, A ^ 2 + Pm * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - Pm * C ^ 2 = D ^ 2) → ¬ (8 * A = 0 ∧ 8 * C = 0) →
    8 * A ≠ 0 ∧ 4 * C = 0 := by decide

variable {p : ℕ} [hp : Fact p.Prime]

/-- `-1` is a non-residue mod `p ≡ 3 (mod 4)`. -/
lemma zmod_sum_sq (hp4 : p % 4 = 3) {x y : ZMod p} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have : IsSquare (-1 : ZMod p) := ⟨x / y, by field_simp; linear_combination -h⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hp4

/-- `2` is a non-residue mod `p ≡ 3 (mod 8)`. -/
lemma zmod_two_sq (hp8 : p % 8 = 3) {x y : ZMod p} (h : 2 * x ^ 2 = y ^ 2) : x = 0 := by
  by_contra hx
  have hp2 : p ≠ 2 := by omega
  have : IsSquare (2 : ZMod p) := ⟨y / x, by field_simp; linear_combination h⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).mp this with h' | h' <;> omega

lemma intCast_zmod_eq {x y : ℤ} (h : x = y) : ((x : ℤ) : ZMod p) = (y : ZMod p) := by rw [h]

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

lemma stepPQ (hp8 : p % 8 = 3) {a : ℕ} {P Q c₁ : ℤ} (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * p * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + p * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * c' ^ 2 = d' ^ 2 := by
  have hp4 : p % 4 = 3 := by omega
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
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
  have hrs' : s < r := lt_of_pow_lt_pow_left₀ 2 hr.le (by rw [h1] at hP; linarith)
  have hcop : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have hkey : (r * s) * (r ^ 2 - s ^ 2) = p * c₁ ^ 2 := by
    rw [h1, h2] at hprod; linarith
  have hodd : (r + s) % 2 = 1 := by omega
  have hsa : IsCoprime (r - s) (r + s) := isCoprime_sub_add hcop hodd
  have hfac : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
  rcases splitp (coprime_diff_sq_mul hcop).symm hkey hrs (by rw [h1] at hP; linarith) with
    ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
  · exfalso
    obtain ⟨α, β, hα, hβ⟩ := split1 hcop he hr hs
    rw [hfac] at hf
    rcases splitp hsa hf (by linarith) (by linarith) with ⟨δ, γ, hδ, hγ⟩ | ⟨δ, γ, hδ, hγ⟩
    · -- α² + β² = p γ²
      have e1 := intCast_zmod_eq (p := p) (show α ^ 2 + β ^ 2 = p * γ ^ 2 by
        rw [← hα, ← hβ]; linarith)
      push_cast at e1
      rw [ZMod.natCast_self, zero_mul] at e1
      obtain ⟨h1', h2'⟩ := zmod_sum_sq hp4 e1
      apply not_prime_dvd_both h4 hp1
      · rw [hα]; exact dvd_sq_of h1'
      · rw [hβ]; exact dvd_sq_of h2'
    · -- α² - β² = p δ², α² + β² = γ²
      have e1 := intCast_zmod_eq (p := p) (show α ^ 2 - β ^ 2 = p * δ ^ 2 by
        rw [← hα, ← hβ]; linarith)
      have e2 := intCast_zmod_eq (p := p) (show α ^ 2 + β ^ 2 = γ ^ 2 by
        rw [← hα, ← hβ]; linarith)
      push_cast at e1 e2
      rw [ZMod.natCast_self, zero_mul] at e1
      have hA : ((α : ℤ) : ZMod p) = 0 :=
        zmod_two_sq hp8 (y := ((γ : ℤ) : ZMod p)) (by linear_combination e1 + e2)
      have hB : ((β : ℤ) : ZMod p) = 0 := by
        rw [hA] at e1
        have : ((β : ℤ) : ZMod p) ^ 2 = 0 := by linear_combination -e1
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      apply not_prime_dvd_both h4 hp1
      · rw [hα]; exact dvd_sq_of hA
      · rw [hβ]; exact dvd_sq_of hB
  · rw [hfac] at hf
    obtain ⟨δ, γ, hδ, hγ⟩ := split1 hsa hf (by linarith) (by linarith)
    rcases splitp hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
    · refine ⟨α.natAbs, β, γ, δ, ?_, ?_, ?_, ?_⟩
      · have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
        have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
        have h0' : r ≤ r ^ 2 := Int.le_self_sq r
        have hs2 : 0 < s ^ 2 := by positivity
        have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
        exact_mod_cast this
      · rintro rfl; simp at hβ; omega
      · rw [Int.natAbs_sq, ← hα, ← hβ, ← hγ]
      · rw [Int.natAbs_sq, ← hα, ← hβ, ← hδ]
    · exfalso
      have e1 := intCast_zmod_eq (p := p) (show p * α ^ 2 + β ^ 2 = γ ^ 2 by
        rw [← hα, ← hβ]; linarith)
      have e2 := intCast_zmod_eq (p := p) (show p * α ^ 2 - β ^ 2 = δ ^ 2 by
        rw [← hα, ← hβ]; linarith)
      push_cast at e1 e2
      rw [ZMod.natCast_self, zero_mul, zero_add] at e1
      rw [ZMod.natCast_self, zero_mul, zero_sub] at e2
      obtain ⟨hG, -⟩ := zmod_sum_sq hp4 (x := ((γ : ℤ) : ZMod p)) (y := ((δ : ℤ) : ZMod p))
        (by linear_combination -e1 - e2)
      have hB : ((β : ℤ) : ZMod p) = 0 := by
        rw [hG] at e1
        have : ((β : ℤ) : ZMod p) ^ 2 = 0 := by linear_combination e1
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      apply not_prime_dvd_both h4 hp1
      · rw [hα]; exact dvd_mul_right _ _
      · rw [hβ]; exact dvd_sq_of hB

lemma stepAny (hp8 : p % 8 = 3) {a : ℕ} {P Q c₁ : ℤ} (hc₁ : c₁ ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = 2 * p * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + p * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * c' ^ 2 = d' ^ 2 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < P * Q := by rw [hprod]; positivity
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push_neg at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact stepPQ hp8 hP hQ h hPQ ha hprod
    · exact stepPQ (c₁ := c₁) hp8 hQ hP h (by rw [Int.gcd_comm]; exact hPQ) (by linarith)
        (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact stepPQ (c₁ := c₁) hp8 (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact stepPQ (c₁ := c₁) hp8 (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

lemma zmod16_p (hp8 : p % 8 = 3) : (((p : ℤ) : ZMod 16) = 3 ∨ ((p : ℤ) : ZMod 16) = 11) := by
  have h : p % 16 = 3 ∨ p % 16 = 11 := by omega
  have e : ((p : ℤ) : ZMod 16) = ((p % 16 : ℕ) : ZMod 16) := by
    push_cast; rw [ZMod.natCast_mod]
  rcases h with h | h <;> rw [e, h] <;> simp

/-- **Genocchi's descent**: for a prime `p ≡ 3 (mod 8)` there are no integers with `c ≠ 0`
such that `a² + p c²` and `a² - p c²` are both squares. -/
theorem genocchi_descent (hp8 : p % 8 = 3) : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
    (a : ℤ) ^ 2 + p * c ^ 2 = b ^ 2 → (a : ℤ) ^ 2 - p * c ^ 2 = d ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro c b d hc hb hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < (p : ℤ) * c ^ 2 := by positivity
    push_cast at hd; nlinarith [sq_nonneg d]
  by_cases hg : Int.gcd (a : ℤ) c = 1
  swap
  · obtain ⟨q, hq, hqa, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    simp only [Int.natAbs_natCast] at hqa
    obtain ⟨a1, rfl⟩ := hqa
    obtain ⟨c1, rfl⟩ := Int.natCast_dvd.mpr hqc
    have hb2 : (q : ℤ) ^ 2 ∣ b ^ 2 := by
      rw [← hb]; exact ⟨a1 ^ 2 + p * c1 ^ 2, by push_cast; ring⟩
    have hd2 : (q : ℤ) ^ 2 ∣ d ^ 2 := by
      rw [← hd]; exact ⟨a1 ^ 2 - p * c1 ^ 2, by push_cast; ring⟩
    obtain ⟨b1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hb2
    obtain ⟨d1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd2
    have ha1 : a1 < q * a1 := by
      have : a1 ≠ 0 := by rintro rfl; simp at ha0
      have := hq.one_lt
      nlinarith [Nat.pos_of_ne_zero ‹a1 ≠ 0›]
    have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 := by have := hq.pos; positivity
    apply IH a1 ha1 c1 b1 d1 (by rintro rfl; simp at hc)
    · have : (q : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 + p * c1 ^ 2) = (q : ℤ) ^ 2 * b1 ^ 2 := by
        push_cast at hb; linear_combination hb
      exact mul_left_cancel₀ hq2.ne' this
    · have : (q : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 - p * c1 ^ 2) = (q : ℤ) ^ 2 * d1 ^ 2 := by
        push_cast at hd; linear_combination hd
      exact mul_left_cancel₀ hq2.ne' this
  have h16 := m16 ((p : ℤ) : ZMod 16) ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16) (zmod16_p hp8)
    ⟨(b : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hb⟩
    ⟨(d : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hd⟩
    (by
      rintro ⟨h1, h2⟩
      have e1 : (16 : ℤ) ∣ 8 * (a : ℤ) := dvd_of_zmod (by push_cast; exact h1)
      have e2 : (16 : ℤ) ∣ 8 * c := dvd_of_zmod (by push_cast; exact h2)
      exact not_prime_dvd_both hg (by norm_num : (1 : ℤ) < 2) (by omega) (by omega))
  obtain ⟨hA, hC⟩ := h16
  have hc4 : (16 : ℤ) ∣ 4 * c := dvd_of_zmod (by push_cast; exact hC)
  have ha_odd : ¬ (2 : ℤ) ∣ (a : ℤ) := by
    intro h2
    apply hA
    have : (16 : ℤ) ∣ 8 * (a : ℤ) := by omega
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (8 * (a : ℤ)) 16).mpr this
    push_cast at this; exact this
  obtain ⟨c₁, rfl⟩ : (2 : ℤ) ∣ c := by omega
  have hbd : (2 : ℤ) ∣ b + d := by
    apply dvd_of_zmod (n := 2)
    have e : ((b : ℤ) : ZMod 2) ^ 2 = ((d : ℤ) : ZMod 2) ^ 2 := by
      have : ((b ^ 2 : ℤ) : ZMod 2) = ((d ^ 2 + 2 * (4 * p * c₁ ^ 2) : ℤ) : ZMod 2) := by
        congr 1; linear_combination -hb + hd
      push_cast at this
      rw [this, show (2 : ZMod 2) = 0 from rfl]; ring
    push_cast; exact m2 _ _ e
  obtain ⟨P, hP⟩ := hbd
  set Q := b - P with hQ
  have hsum : P ^ 2 + Q ^ 2 = (a : ℤ) ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hprod : P * Q = 2 * p * c₁ ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hc₁ : c₁ ≠ 0 := by rintro rfl; simp at hc
  have hPQ : Int.gcd P Q = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqP, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hP' : (q : ℤ) ∣ P := Int.natCast_dvd.mpr hqP
    have hQ' : (q : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
    have hqa : (q : ℤ) ∣ (a : ℤ) := by
      apply Int.Prime.dvd_pow' (k := 2) hq
      rw [← hsum]; exact dvd_add (dvd_pow hP' two_ne_zero) (dvd_pow hQ' two_ne_zero)
    have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
    have h6 : (q : ℤ) ∣ (2 * p) * c₁ ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hP' Q
    rcases Int.Prime.dvd_mul' hq h6 with h6' | hc'
    · rcases Int.Prime.dvd_mul' hq h6' with h2 | h2
      · have : q ∣ 2 := by exact_mod_cast h2
        have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
        subst hq2
        exact ha_odd (by exact_mod_cast hqa)
      · have : q ∣ p := by exact_mod_cast h2
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp this
        subst hqp
        have hbq : (q : ℤ) ∣ b := by
          have : b = P + Q := by rw [hQ]; ring
          rw [this]; exact dvd_add hP' hQ'
        have h9 : (q : ℤ) * q ∣ q * (2 * c₁) ^ 2 := by
          have e : (q : ℤ) * (2 * c₁) ^ 2 = b ^ 2 - (a : ℤ) ^ 2 := by linarith
          rw [e]
          obtain ⟨u, hu⟩ := hbq
          obtain ⟨v, hv⟩ := hqa
          exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; ring⟩
        have h3c : (q : ℤ) ∣ (2 * c₁) := by
          apply Int.Prime.dvd_pow' (k := 2) hq
          exact (mul_dvd_mul_iff_left hp0.ne').mp h9
        exact not_prime_dvd_both hg hq1 hqa h3c
    · have hqc : (q : ℤ) ∣ c₁ := Int.Prime.dvd_pow' hq hc'
      exact not_prime_dvd_both hg hq1 hqa (dvd_mul_of_dvd_right hqc 2)
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAny hp8 hc₁ hPQ hsum hprod
  exact IH a' hlt c' b' d' hc' hb' hd'

end MarloweGeno


namespace CongruentNumberPQ
open MarloweGeno

/- ## Genocchi's two-prime case: `pq` is not congruent for distinct primes
`p ≡ q ≡ 3 (mod 8)`.

If `a² ± pq c²` are both squares (`c ≠ 0`), a 16-adic analysis (now `pq ≡ 1` or
`9` modulo 16) still forces `a` odd and `4 ∣ c`. The associated primitive
Pythagorean triple has `PQ = 2pq c₁²`, so the coprime factors `r`, `s`,
`r-s`, `r+s` have product `pq·□`. Of the ways to split the two primes, every
case except `r = α²`, `s = pq β²` dies: either `-1` or `2` is a non-residue
modulo `p` or `q`, or quadratic reciprocity is violated. The surviving case
is a strictly smaller solution. -/

set_option maxRecDepth 10000 in
theorem m16_pq : ∀ Pm A C : ZMod 16, (Pm = 1 ∨ Pm = 9) →
    (∃ B : ZMod 16, A ^ 2 + Pm * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - Pm * C ^ 2 = D ^ 2) →
    ¬ (8 * A = 0 ∧ 8 * C = 0) →
    8 * A ≠ 0 ∧ 4 * C = 0 := by decide

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma zmod16_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    (((p * q : ℤ) : ZMod 16) = 1 ∨ ((p * q : ℤ) : ZMod 16) = 9) := by
  have hp16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  have hq16 : q % 16 = 3 ∨ q % 16 = 11 := by omega
  have ep : ((p : ℤ) : ZMod 16) = ((p % 16 : ℕ) : ZMod 16) := by
    push_cast; rw [ZMod.natCast_mod]
  have eq : ((q : ℤ) : ZMod 16) = ((q % 16 : ℕ) : ZMod 16) := by
    push_cast; rw [ZMod.natCast_mod]
  have e : ((p * q : ℤ) : ZMod 16) = ((p : ℤ) : ZMod 16) * ((q : ℤ) : ZMod 16) := by
    push_cast; rfl
  rw [e, ep, eq]
  rcases hp16 with hp16 | hp16 <;> rcases hq16 with hq16 | hq16 <;> rw [hp16, hq16] <;> decide

lemma two_ne_zmod (h8 : p % 8 = 3) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
  omega

lemma zmod_s_of_sum {n : ℕ} {r s : ℤ}
    (hr : ((r : ℤ) : ZMod n) = 0) (hrs : ((r + s : ℤ) : ZMod n) = 0) :
    ((s : ℤ) : ZMod n) = 0 := by
  have : ((s : ℤ) : ZMod n) = ((r + s : ℤ) : ZMod n) - ((r : ℤ) : ZMod n) := by
    push_cast; ring
  rw [this, hrs, hr, sub_zero]

lemma zmod_s_of_diff {n : ℕ} {r s : ℤ}
    (hr : ((r : ℤ) : ZMod n) = 0) (hrms : ((r - s : ℤ) : ZMod n) = 0) :
    ((s : ℤ) : ZMod n) = 0 := by
  have : ((s : ℤ) : ZMod n) = ((r : ℤ) : ZMod n) - ((r - s : ℤ) : ZMod n) := by
    push_cast; ring
  rw [this, hr, hrms, sub_zero]

lemma two_mul_sq_eq_prime (hp8 : p % 8 = 3) (hpq : p ≠ q) {x y : ZMod p}
    (h : (2 : ZMod p) * x ^ 2 = (q : ZMod p) * y ^ 2) (hy : y ≠ 0) :
    ¬ IsSquare (q : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
  have hx : x ≠ 0 := by
    rintro rfl
    have : (q : ZMod p) * y ^ 2 = 0 := by simpa using h.symm
    have : y ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left hq0
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  intro hs
  obtain ⟨t, ht⟩ := hs
  have h2 : IsSquare (2 : ZMod p) := ⟨t * y / x, by
    have : x ≠ 0 := hx
    field_simp
    have ht' : t ^ 2 = (q : ZMod p) := by rw [pow_two, ht]
    rw [ht']
    exact h⟩
  rcases (ZMod.exists_sq_eq_two_iff hp2).mp h2 with h' | h' <;> omega

lemma neg_mul_sq_eq_prime (hp4 : p % 4 = 3) (hpq : p ≠ q) {x y : ZMod p}
    (h : x ^ 2 + (q : ZMod p) * y ^ 2 = 0) (hy : y ≠ 0) :
    ¬ IsSquare (q : ZMod p) := by
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
  have hx : x ≠ 0 := by
    rintro rfl
    have : (q : ZMod p) * y ^ 2 = 0 := by simpa using h
    have : y ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left hq0
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  intro hs
  obtain ⟨t, ht⟩ := hs
  have : IsSquare (-1 : ZMod p) := ⟨t * y / x, by
    have : x ≠ 0 := hx
    field_simp
    have ht' : t ^ 2 = (q : ZMod p) := by rw [pow_two, ht]
    rw [ht']
    have h' : (q : ZMod p) * y ^ 2 = -x ^ 2 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact h
    convert h'.symm using 1 <;> ring_nf⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hp4

lemma residues_flip (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    IsSquare (q : ZMod p) ↔ ¬ IsSquare (p : ZMod q) :=
  ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by omega) hpq

lemma not_both_nonsquare (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q)
    (h1 : ¬ IsSquare (q : ZMod p)) (h2 : ¬ IsSquare (p : ZMod q)) : False := by
  have := (residues_flip hp8 hq8 hpq).mpr (by
    intro h; exact h2 h)
  exact h1 this

/-- Coprime positive `X Y` with `X Y = p q c²`. -/
lemma splitpq {X Y c : ℤ} (hpq : p ≠ q) (h : IsCoprime X Y)
    (heq : X * Y = (p : ℤ) * q * c ^ 2) (hX : 0 < X) (hY : 0 < Y) :
    (∃ α γ, X = α ^ 2 ∧ Y = (p : ℤ) * q * γ ^ 2) ∨
      (∃ α γ, X = (p : ℤ) * q * α ^ 2 ∧ Y = γ ^ 2) ∨
        (∃ α γ, X = (p : ℤ) * α ^ 2 ∧ Y = (q : ℤ) * γ ^ 2) ∨
          (∃ α γ, X = (q : ℤ) * α ^ 2 ∧ Y = (p : ℤ) * γ ^ 2) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have h3 : (p : ℤ) ∣ X * Y := ⟨(q : ℤ) * c ^ 2, by rw [heq]; ring⟩
  rcases Int.Prime.dvd_mul' hp.out h3 with ⟨X', rfl⟩ | ⟨Y', rfl⟩
  · have hc : IsCoprime X' Y := h.of_mul_left_right
    have e : X' * Y = (q : ℤ) * c ^ 2 := by
      apply mul_left_cancel₀ hp0.ne'
      calc (p : ℤ) * (X' * Y) = (p * X') * Y := by ring
        _ = (p : ℤ) * q * c ^ 2 := heq
        _ = (p : ℤ) * (q * c ^ 2) := by ring
    have hX' : 0 < X' := pos_of_mul_pos_right hX hp0.le
    rcases splitp (p := q) hc e hX' hY with ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨α, γ, by rw [hα], hγ⟩
    · exact Or.inr <| Or.inl ⟨α, γ, by rw [hα]; ring, hγ⟩
  · have hc : IsCoprime X Y' := h.of_mul_right_right
    have e : X * Y' = (q : ℤ) * c ^ 2 := by
      apply mul_left_cancel₀ hp0.ne'
      calc (p : ℤ) * (X * Y') = X * (p * Y') := by ring
        _ = (p : ℤ) * q * c ^ 2 := heq
        _ = (p : ℤ) * (q * c ^ 2) := by ring
    have hY' : 0 < Y' := pos_of_mul_pos_right hY hp0.le
    rcases splitp (p := q) hc e hX hY' with ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩
    · exact Or.inl ⟨α, γ, hα, by rw [hγ]; ring⟩
    · exact Or.inr <| Or.inr <| Or.inr ⟨α, γ, hα, by rw [hγ]⟩


/-- Descent step for `n = pq`, `p ≠ q` both `≡ 3 (mod 8)`. -/
lemma stepPQ (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q)
    {a : ℕ} {P Q c₁ : ℤ} (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * p * q * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + p * q * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * q * c' ^ 2 = d' ^ 2 := by
  have hp4 : p % 4 = 3 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.out.one_lt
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
  have hcop : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have hkey : (r * s) * (r ^ 2 - s ^ 2) = (p : ℤ) * q * c₁ ^ 2 := by
    rw [h1, h2] at hprod; linarith
  have hodd : (r + s) % 2 = 1 := by omega
  have hsa : IsCoprime (r - s) (r + s) := isCoprime_sub_add hcop hodd
  have hfac : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
  have hrms : 0 < r - s := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ r + s); linarith
  have hsum_pos : 0 < r + s := by nlinarith
  have hp' : (p : ℤ) ∣ r → (p : ℤ) ∣ s → False :=
    fun hr hs => not_prime_dvd_both h4 hp1 hr hs
  have hq' : (q : ℤ) ∣ r → (q : ℤ) ∣ s → False :=
    fun hr hs => not_prime_dvd_both h4 hq1 hr hs
  rcases splitpq (p := p) (q := q) hpq (coprime_diff_sq_mul hcop).symm hkey hrs
      (by rw [h1] at hP; linarith) with hA | hB | hC | hD
  · -- A: rs = α², (r-s)(r+s) = pq γ²
    exfalso
    obtain ⟨e, f, he, hf⟩ := hA
    obtain ⟨α, β, hα, hβ⟩ := split1 hcop he hr hs
    rw [hfac] at hf
    rcases splitpq (p := p) (q := q) hpq hsa hf hrms hsum_pos with hA1 | hA2 | hA3 | hA4
    · obtain ⟨δ, γ, hδ, hγ⟩ := hA1
      have e1 := intCast_zmod_eq (p := p) (show α ^ 2 + β ^ 2 = p * q * γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      push_cast at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      obtain ⟨h1', h2'⟩ := zmod_sum_sq (p := p) hp4 e1
      exact hp' (by rw [hα]; exact dvd_sq_of (p := p) h1') (by rw [hβ]; exact dvd_sq_of (p := p) h2')
    · obtain ⟨δ, γ, hδ, hγ⟩ := hA2
      have e1 := intCast_zmod_eq (p := p) (show α ^ 2 - β ^ 2 = p * q * δ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      have e2 := intCast_zmod_eq (p := p) (show α ^ 2 + β ^ 2 = γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      push_cast at e1 e2
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      have hAα : ((α : ℤ) : ZMod p) = 0 :=
        zmod_two_sq (p := p) hp8 (y := ((γ : ℤ) : ZMod p)) (by linear_combination e1 + e2)
      have hBβ : ((β : ℤ) : ZMod p) = 0 := by
        rw [hAα] at e1
        have : ((β : ℤ) : ZMod p) ^ 2 = 0 := by linear_combination -e1
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      exact hp' (by rw [hα]; exact dvd_sq_of (p := p) hAα) (by rw [hβ]; exact dvd_sq_of (p := p) hBβ)
    · obtain ⟨δ, γ, hδ, hγ⟩ := hA3
      -- r-s = p δ², r+s = q γ², r=α², s=β²
      have e1 := intCast_zmod_eq (p := p) (show 2 * α ^ 2 = p * δ ^ 2 + q * γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      have e2 := intCast_zmod_eq (p := q) (show 2 * α ^ 2 = p * δ ^ 2 + q * γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      push_cast at e1 e2
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e2
      have hγ0 : ((γ : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hα0 : ((α : ℤ) : ZMod p) = 0 := by
          have : (2 : ZMod p) * ((α : ℤ) : ZMod p) ^ 2 = 0 := by simpa [h0] using e1
          exact pow_eq_zero_iff two_ne_zero |>.mp
            ((mul_eq_zero.mp this).resolve_left (two_ne_zmod (p := p) hp8))
        have hr0 : ((r : ℤ) : ZMod p) = 0 := by
          have er := intCast_zmod_eq (p := p) hα
          push_cast at er; rw [hα0] at er; simpa using er
        have hs0 : ((s : ℤ) : ZMod p) = 0 := by
          have hrs0 : ((r + s : ℤ) : ZMod p) = 0 := by rw [hγ]; push_cast; simp [h0]
          exact zmod_s_of_sum hr0 hrs0
        exact hp' (by rw [hα]; exact dvd_sq_of (p := p) hα0) (dvd_of_zmod hs0)
      have hδ0 : ((δ : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        have hα0 : ((α : ℤ) : ZMod q) = 0 := by
          have : (2 : ZMod q) * ((α : ℤ) : ZMod q) ^ 2 = 0 := by simpa [h0] using e2
          exact pow_eq_zero_iff two_ne_zero |>.mp
            ((mul_eq_zero.mp this).resolve_left (two_ne_zmod (p := q) hq8))
        have hr0 : ((r : ℤ) : ZMod q) = 0 := by
          have er := intCast_zmod_eq (p := q) hα
          push_cast at er; rw [hα0] at er; simpa using er
        have hs0 : ((s : ℤ) : ZMod q) = 0 := by
          have hrms0 : ((r - s : ℤ) : ZMod q) = 0 := by rw [hδ]; push_cast; simp [h0]
          exact zmod_s_of_diff hr0 hrms0
        exact hq' (by rw [hα]; exact dvd_sq_of (p := q) hα0) (dvd_of_zmod hs0)
      have nsq1 : ¬ IsSquare (q : ZMod p) :=
        two_mul_sq_eq_prime (p := p) (q := q) hp8 hpq e1 hγ0
      have nsq2 : ¬ IsSquare (p : ZMod q) :=
        two_mul_sq_eq_prime (p := q) (q := p) hq8 hpq.symm e2 hδ0
      exact not_both_nonsquare hp8 hq8 hpq nsq1 nsq2
    · obtain ⟨δ, γ, hδ, hγ⟩ := hA4
      -- r-s = q δ², r+s = p γ²
      have e1 := intCast_zmod_eq (p := p) (show 2 * α ^ 2 = q * δ ^ 2 + p * γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      have e2 := intCast_zmod_eq (p := q) (show 2 * α ^ 2 = q * δ ^ 2 + p * γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      push_cast at e1 e2
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e2
      have hδ0 : ((δ : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hα0 : ((α : ℤ) : ZMod p) = 0 := by
          have : (2 : ZMod p) * ((α : ℤ) : ZMod p) ^ 2 = 0 := by simpa [h0] using e1
          exact pow_eq_zero_iff two_ne_zero |>.mp
            ((mul_eq_zero.mp this).resolve_left (two_ne_zmod (p := p) hp8))
        have hr0 : ((r : ℤ) : ZMod p) = 0 := by
          have er := intCast_zmod_eq (p := p) hα
          push_cast at er; rw [hα0] at er; simpa using er
        have hs0 : ((s : ℤ) : ZMod p) = 0 := by
          have hrms0 : ((r - s : ℤ) : ZMod p) = 0 := by rw [hδ]; push_cast; simp [h0]
          exact zmod_s_of_diff hr0 hrms0
        exact hp' (by rw [hα]; exact dvd_sq_of (p := p) hα0) (dvd_of_zmod hs0)
      have hγ0 : ((γ : ℤ) : ZMod q) ≠ 0 := by
        intro h0
        have hα0 : ((α : ℤ) : ZMod q) = 0 := by
          have : (2 : ZMod q) * ((α : ℤ) : ZMod q) ^ 2 = 0 := by simpa [h0] using e2
          exact pow_eq_zero_iff two_ne_zero |>.mp
            ((mul_eq_zero.mp this).resolve_left (two_ne_zmod (p := q) hq8))
        have hr0 : ((r : ℤ) : ZMod q) = 0 := by
          have er := intCast_zmod_eq (p := q) hα
          push_cast at er; rw [hα0] at er; simpa using er
        have hs0 : ((s : ℤ) : ZMod q) = 0 := by
          have hrs0 : ((r + s : ℤ) : ZMod q) = 0 := by rw [hγ]; push_cast; simp [h0]
          exact zmod_s_of_sum hr0 hrs0
        exact hq' (by rw [hα]; exact dvd_sq_of (p := q) hα0) (dvd_of_zmod hs0)
      have nsq1 : ¬ IsSquare (q : ZMod p) :=
        two_mul_sq_eq_prime (p := p) (q := q) hp8 hpq e1 hδ0
      have nsq2 : ¬ IsSquare (p : ZMod q) :=
        two_mul_sq_eq_prime (p := q) (q := p) hq8 hpq.symm e2 hγ0
      exact not_both_nonsquare hp8 hq8 hpq nsq1 nsq2
  · -- B: rs = pq α², (r-s)(r+s) = γ²
    obtain ⟨e, f, he, hf⟩ := hB
    rw [hfac] at hf
    obtain ⟨δ, γ, hδ, hγ⟩ := split1 hsa hf hrms hsum_pos
    rcases splitpq (p := p) (q := q) hpq hcop he hr hs with hB1 | hB2 | hB3 | hB4
    · -- r = α², s = pq β² : smaller solution
      obtain ⟨α, β, hα, hβ⟩ := hB1
      refine ⟨α.natAbs, β, γ, δ, ?_, ?_, ?_, ?_⟩
      · have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
        have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
        have h0' : r ≤ r ^ 2 := Int.le_self_sq r
        have hs2 : 0 < s ^ 2 := by positivity
        have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
        exact_mod_cast this
      · rintro rfl; simp at hβ; omega
      · rw [Int.natAbs_sq]; linarith [hα, hβ, hγ]
      · rw [Int.natAbs_sq]; linarith [hα, hβ, hδ]
    · exfalso
      obtain ⟨α, β, hα, hβ⟩ := hB2
      have e1 := intCast_zmod_eq (p := p) (show p * q * α ^ 2 + β ^ 2 = γ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      have e2 := intCast_zmod_eq (p := p) (show p * q * α ^ 2 - β ^ 2 = δ ^ 2 by
        linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
      push_cast at e1 e2
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e2
      obtain ⟨hG, -⟩ := zmod_sum_sq (p := p) hp4 (x := ((γ : ℤ) : ZMod p))
        (y := ((δ : ℤ) : ZMod p)) (by linear_combination -e1 - e2)
      have hBβ : ((β : ℤ) : ZMod p) = 0 := by
        rw [hG] at e1
        exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination e1)
      exact hp' (by rw [hα]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (by rw [hβ]; exact dvd_sq_of (p := p) hBβ)
    · exfalso
      obtain ⟨α, β, hα, hβ⟩ := hB3
      have e1 := intCast_zmod_eq (p := p) (show γ ^ 2 + δ ^ 2 = 2 * p * α ^ 2 by
        have : (r + s) + (r - s) = 2 * r := by ring
        linarith [this, hα, hγ, hδ])
      push_cast at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      obtain ⟨hG, hD⟩ := zmod_sum_sq (p := p) hp4 (x := ((γ : ℤ) : ZMod p))
        (y := ((δ : ℤ) : ZMod p)) (by linear_combination e1)
      exact hp' (by rw [hα]; exact dvd_mul_right _ _) (by
        have hs0 : ((s : ℤ) : ZMod p) = 0 := by
          have hs' := intCast_zmod_eq (p := p) (show 2 * s = γ ^ 2 - δ ^ 2 by
            have : (2 : ℤ) * s = (r + s) - (r - s) := by ring
            linarith [this, hγ, hδ])
          push_cast at hs'
          rw [hG, hD] at hs'
          exact (mul_eq_zero.mp (by simpa using hs')).resolve_left (two_ne_zmod (p := p) hp8)
        have hq0 : (q : ZMod p) ≠ 0 := by
          intro h0
          have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
        have e3 := intCast_zmod_eq (p := p) hβ
        push_cast at e3
        have : (s : ZMod p) = (q : ZMod p) * ((β : ℤ) : ZMod p) ^ 2 := e3
        rw [hs0] at this
        have hβ0 : ((β : ℤ) : ZMod p) = 0 :=
          pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hq0)
        rw [hβ]; exact dvd_mul_of_dvd_right (dvd_sq_of (p := p) hβ0) _)
    · exfalso
      obtain ⟨α, β, hα, hβ⟩ := hB4
      have e1 := intCast_zmod_eq (p := q) (show γ ^ 2 + δ ^ 2 = 2 * q * α ^ 2 by
        have : (r + s) + (r - s) = 2 * r := by ring
        linarith [this, hα, hγ, hδ])
      push_cast at e1
      simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
      obtain ⟨hG, hD⟩ := zmod_sum_sq (p := q) hq4 (x := ((γ : ℤ) : ZMod q))
        (y := ((δ : ℤ) : ZMod q)) (by linear_combination e1)
      exact hq' (by rw [hα]; exact dvd_mul_right _ _) (by
        have hq0p : (p : ZMod q) ≠ 0 := by
          intro h0
          have : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
          exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp this)
        have e3 := intCast_zmod_eq (p := q) hβ
        push_cast at e3
        have hs0 : ((s : ℤ) : ZMod q) = 0 := by
          have hs' := intCast_zmod_eq (p := q) (show 2 * s = γ ^ 2 - δ ^ 2 by
            have : (2 : ℤ) * s = (r + s) - (r - s) := by ring
            linarith [this, hγ, hδ])
          push_cast at hs'
          rw [hG, hD] at hs'
          exact (mul_eq_zero.mp (by simpa using hs')).resolve_left (two_ne_zmod (p := q) hq8)
        have : (s : ZMod q) = (p : ZMod q) * ((β : ℤ) : ZMod q) ^ 2 := e3
        rw [hs0] at this
        have hβ0 : ((β : ℤ) : ZMod q) = 0 :=
          pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hq0p)
        rw [hβ]; exact dvd_mul_of_dvd_right (dvd_sq_of (p := q) hβ0) _)

  · -- C: rs = p e², (r-s)(r+s) = q f²
    exfalso
    obtain ⟨e, f, he, hf⟩ := hC
    rw [hfac] at hf
    rcases splitp (p := p) hcop he hr hs with hC1 | hC2
    · obtain ⟨α, β, hα, hβ⟩ := hC1
      -- r = α², s = p β²
      rcases splitp (p := q) hsa hf hrms hsum_pos with hC1a | hC1b
      · obtain ⟨δ, γ, hδ, hγ⟩ := hC1a
        -- r-s = δ², r+s = q γ²
        have e1 := intCast_zmod_eq (p := q) (show 2 * α ^ 2 = δ ^ 2 + q * γ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have hAα : ((α : ℤ) : ZMod q) = 0 :=
          zmod_two_sq (p := q) hq8 (y := ((δ : ℤ) : ZMod q)) (by linear_combination e1)
        have hδ0 : ((δ : ℤ) : ZMod q) = 0 := by
          rw [hAα] at e1
          simp [zero_pow two_ne_zero] at e1
          exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
        exact hq' (by rw [hα]; exact dvd_sq_of (p := q) hAα) (by
          have hs0 : ((s : ℤ) : ZMod q) = 0 := by
            have hr0 : ((r : ℤ) : ZMod q) = 0 := by rw [hα]; push_cast; simp [hAα]
            have hrms0 : ((r - s : ℤ) : ZMod q) = 0 := by rw [hδ]; push_cast; simp [hδ0]
            exact zmod_s_of_diff hr0 hrms0
          rw [hβ]
          have hq0 : (p : ZMod q) ≠ 0 := by
            intro h0
            have : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
            exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp this)
          have eβ := intCast_zmod_eq (p := q) hβ
          push_cast at eβ
          -- s = p β²
          have : (s : ZMod q) = (p : ZMod q) * ((β : ℤ) : ZMod q) ^ 2 := eβ
          rw [hs0] at this
          have hβ0 : ((β : ℤ) : ZMod q) = 0 :=
            pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hq0)
          exact dvd_mul_of_dvd_right (dvd_sq_of (p := q) hβ0) _)
      · obtain ⟨δ, γ, hδ, hγ⟩ := hC1b
        -- r-s = q δ², r+s = γ²
        have e1 := intCast_zmod_eq (p := q) (show 2 * α ^ 2 = q * δ ^ 2 + γ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have hAα : ((α : ℤ) : ZMod q) = 0 :=
          zmod_two_sq (p := q) hq8 (y := ((γ : ℤ) : ZMod q)) (by linear_combination e1)
        have hγ0 : ((γ : ℤ) : ZMod q) = 0 := by
          rw [hAα] at e1
          simp [zero_pow two_ne_zero] at e1
          exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
        exact hq' (by rw [hα]; exact dvd_sq_of (p := q) hAα) (by
          have hs0 : ((s : ℤ) : ZMod q) = 0 := by
            have hr0 : ((r : ℤ) : ZMod q) = 0 := by rw [hα]; push_cast; simp [hAα]
            have hrs0 : ((r + s : ℤ) : ZMod q) = 0 := by rw [hγ]; push_cast; simp [hγ0]
            exact zmod_s_of_sum hr0 hrs0
          rw [hβ]
          have hq0 : (p : ZMod q) ≠ 0 := by
            intro h0
            have : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
            exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp this)
          have eβ := intCast_zmod_eq (p := q) hβ
          push_cast at eβ
          have : (s : ZMod q) = (p : ZMod q) * ((β : ℤ) : ZMod q) ^ 2 := eβ
          rw [hs0] at this
          have hβ0 : ((β : ℤ) : ZMod q) = 0 :=
            pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hq0)
          exact dvd_mul_of_dvd_right (dvd_sq_of (p := q) hβ0) _)
    · obtain ⟨α, β, hα, hβ⟩ := hC2
      -- r = p α², s = β²
      rcases splitp (p := q) hsa hf hrms hsum_pos with hC2a | hC2b
      · obtain ⟨δ, γ, hδ, hγ⟩ := hC2a
        -- r-s = δ², r+s = q γ²
        have e1 := intCast_zmod_eq (p := p) (show p * α ^ 2 - β ^ 2 = δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have e1' : ((β : ℤ) : ZMod p) ^ 2 + ((δ : ℤ) : ZMod p) ^ 2 = 0 := by
          exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp e1)
        obtain ⟨hBβ, hD⟩ := zmod_sum_sq (p := p) hp4 (x := ((β : ℤ) : ZMod p))
          (y := ((δ : ℤ) : ZMod p)) e1'
        exact hp' (by rw [hα]; exact dvd_mul_right _ _) (by rw [hβ]; exact dvd_sq_of (p := p) hBβ)
      · obtain ⟨δ, γ, hδ, hγ⟩ := hC2b
        -- r-s = q δ², r+s = γ²
        have e1 := intCast_zmod_eq (p := p) (show p * α ^ 2 - β ^ 2 = q * δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        have e2 := intCast_zmod_eq (p := q) (show 2 * p * α ^ 2 = γ ^ 2 + q * δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1 e2
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e2
        have hδ0 : ((δ : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hβ0 : ((β : ℤ) : ZMod p) = 0 := by
            rw [h0] at e1
            simp [zero_pow two_ne_zero] at e1
            exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
          exact hp' (by rw [hα]; exact dvd_mul_right _ _) (by rw [hβ]; exact dvd_sq_of (p := p) hβ0)
        have hα0 : ((α : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hγ0 : ((γ : ℤ) : ZMod q) = 0 := by
            rw [h0] at e2
            simp [zero_pow two_ne_zero] at e2
            exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e2)
          exact hq' (by
            have er := intCast_zmod_eq (p := q) hα
            push_cast at er
            simp [h0] at er
            have : ((r : ℤ) : ZMod q) = 0 := by simpa using er
            exact dvd_of_zmod this) (by
            have hr0 : ((r : ℤ) : ZMod q) = 0 := by rw [hα]; push_cast; simp [h0]
            have hrs0 : ((r + s : ℤ) : ZMod q) = 0 := by rw [hγ]; push_cast; simp [hγ0]
            have hs0 : ((s : ℤ) : ZMod q) = 0 := zmod_s_of_sum hr0 hrs0
            simpa [hβ] using dvd_of_zmod hs0)
        have nsq1 : ¬ IsSquare (q : ZMod p) :=
          neg_mul_sq_eq_prime (p := p) (q := q) hp4 hpq
            (x := ((β : ℤ) : ZMod p)) (y := ((δ : ℤ) : ZMod p))
            (by exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp e1)) hδ0
        have nsq2 : ¬ IsSquare (p : ZMod q) := by
          have hp2 : q ≠ 2 := by omega
          intro hs
          -- (γ / α)² = 2 p, so 2p is a square, hence 2 is a square iff p is
          have heq : (2 : ZMod q) * (p : ZMod q) = (γ / α : ZMod q) * (γ / α) := by
            have hαz : ((α : ℤ) : ZMod q) ≠ 0 := hα0
            field_simp
            simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using e2
          have : IsSquare ((2 : ZMod q) * (p : ZMod q)) := ⟨γ / α, heq⟩
          have h2 : IsSquare (2 : ZMod q) := by
            obtain ⟨t, ht⟩ := this
            obtain ⟨u, hu⟩ := hs
            have hu0 : u ≠ 0 := by
              rintro rfl
              have pq0 : (p : ZMod q) ≠ 0 := by
                intro h0
                have : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
                exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp this)
              exact pq0 (by simp [hu])
            refine ⟨t / u, ?_⟩
            field_simp
            calc (2 : ZMod q) * u ^ 2 = (2 : ZMod q) * (u * u) := by rw [pow_two]
              _ = (2 : ZMod q) * (p : ZMod q) := by rw [← hu]
              _ = t * t := ht
              _ = t ^ 2 := by rw [pow_two]
          rcases (ZMod.exists_sq_eq_two_iff hp2).mp h2 with h' | h' <;> omega
        exact not_both_nonsquare hp8 hq8 hpq nsq1 nsq2
  · -- D: rs = q e², (r-s)(r+s) = p f²  (C with p ↔ q)
    exfalso
    obtain ⟨e, f, he, hf⟩ := hD
    rw [hfac] at hf
    rcases splitp (p := q) hcop he hr hs with hD1 | hD2
    · obtain ⟨α, β, hα, hβ⟩ := hD1
      -- r = α², s = q β²
      rcases splitp (p := p) hsa hf hrms hsum_pos with hD1a | hD1b
      · obtain ⟨δ, γ, hδ, hγ⟩ := hD1a
        have e1 := intCast_zmod_eq (p := p) (show 2 * α ^ 2 = δ ^ 2 + p * γ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have hAα : ((α : ℤ) : ZMod p) = 0 :=
          zmod_two_sq (p := p) hp8 (y := ((δ : ℤ) : ZMod p)) (by linear_combination e1)
        have hδ0 : ((δ : ℤ) : ZMod p) = 0 := by
          rw [hAα] at e1
          simp [zero_pow two_ne_zero] at e1
          exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
        exact hp' (by rw [hα]; exact dvd_sq_of (p := p) hAα) (by
          have hs0 : ((s : ℤ) : ZMod p) = 0 := by
            have hr0 : ((r : ℤ) : ZMod p) = 0 := by rw [hα]; push_cast; simp [hAα]
            have hrms0 : ((r - s : ℤ) : ZMod p) = 0 := by rw [hδ]; push_cast; simp [hδ0]
            exact zmod_s_of_diff hr0 hrms0
          rw [hβ]
          have hp0q : (q : ZMod p) ≠ 0 := by
            intro h0
            have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
          have eβ := intCast_zmod_eq (p := p) hβ
          push_cast at eβ
          have : (s : ZMod p) = (q : ZMod p) * ((β : ℤ) : ZMod p) ^ 2 := eβ
          rw [hs0] at this
          have hβ0 : ((β : ℤ) : ZMod p) = 0 :=
            pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hp0q)
          exact dvd_mul_of_dvd_right (dvd_sq_of (p := p) hβ0) _)
      · obtain ⟨δ, γ, hδ, hγ⟩ := hD1b
        have e1 := intCast_zmod_eq (p := p) (show 2 * α ^ 2 = p * δ ^ 2 + γ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have hAα : ((α : ℤ) : ZMod p) = 0 :=
          zmod_two_sq (p := p) hp8 (y := ((γ : ℤ) : ZMod p)) (by linear_combination e1)
        have hγ0 : ((γ : ℤ) : ZMod p) = 0 := by
          rw [hAα] at e1
          simp [zero_pow two_ne_zero] at e1
          exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
        exact hp' (by rw [hα]; exact dvd_sq_of (p := p) hAα) (by
          have hs0 : ((s : ℤ) : ZMod p) = 0 := by
            have hr0 : ((r : ℤ) : ZMod p) = 0 := by rw [hα]; push_cast; simp [hAα]
            have hrs0 : ((r + s : ℤ) : ZMod p) = 0 := by rw [hγ]; push_cast; simp [hγ0]
            exact zmod_s_of_sum hr0 hrs0
          rw [hβ]
          have hp0q : (q : ZMod p) ≠ 0 := by
            intro h0
            have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
            exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
          have eβ := intCast_zmod_eq (p := p) hβ
          push_cast at eβ
          have : (s : ZMod p) = (q : ZMod p) * ((β : ℤ) : ZMod p) ^ 2 := eβ
          rw [hs0] at this
          have hβ0 : ((β : ℤ) : ZMod p) = 0 :=
            pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this.symm).resolve_left hp0q)
          exact dvd_mul_of_dvd_right (dvd_sq_of (p := p) hβ0) _)
    · obtain ⟨α, β, hα, hβ⟩ := hD2
      -- r = q α², s = β²
      rcases splitp (p := p) hsa hf hrms hsum_pos with hD2a | hD2b
      · obtain ⟨δ, γ, hδ, hγ⟩ := hD2a
        have e1 := intCast_zmod_eq (p := q) (show q * α ^ 2 - β ^ 2 = δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        have e1' : ((β : ℤ) : ZMod q) ^ 2 + ((δ : ℤ) : ZMod q) ^ 2 = 0 := by
          exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp e1)
        obtain ⟨hBβ, hD⟩ := zmod_sum_sq (p := q) hq4 (x := ((β : ℤ) : ZMod q))
          (y := ((δ : ℤ) : ZMod q)) e1'
        exact hq' (by rw [hα]; exact dvd_mul_right _ _) (by rw [hβ]; exact dvd_sq_of (p := q) hBβ)
      · obtain ⟨δ, γ, hδ, hγ⟩ := hD2b
        have e1 := intCast_zmod_eq (p := q) (show q * α ^ 2 - β ^ 2 = p * δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        have e2 := intCast_zmod_eq (p := p) (show 2 * q * α ^ 2 = γ ^ 2 + p * δ ^ 2 by
          linarith [hα, hβ, hδ, hγ,
          show (2 : ℤ) * r = (r - s) + (r + s) by ring,
          show (2 : ℤ) * s = (r + s) - (r - s) by ring])
        push_cast at e1 e2
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e1
        simp [ZMod.natCast_self, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] at e2
        have hδ0 : ((δ : ℤ) : ZMod q) ≠ 0 := by
          intro h0
          have hβ0 : ((β : ℤ) : ZMod q) = 0 := by
            rw [h0] at e1
            simp [zero_pow two_ne_zero] at e1
            exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e1)
          exact hq' (by rw [hα]; exact dvd_mul_right _ _) (by rw [hβ]; exact dvd_sq_of (p := q) hβ0)
        have hα0 : ((α : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hγ0 : ((γ : ℤ) : ZMod p) = 0 := by
            rw [h0] at e2
            simp [zero_pow two_ne_zero] at e2
            exact pow_eq_zero_iff two_ne_zero |>.mp (by simpa [eq_comm] using e2)
          exact hp' (by
            have er := intCast_zmod_eq (p := p) hα
            push_cast at er
            simp [h0] at er
            exact dvd_of_zmod (by simpa using er)) (by
            have hr0 : ((r : ℤ) : ZMod p) = 0 := by rw [hα]; push_cast; simp [h0]
            have hrs0 : ((r + s : ℤ) : ZMod p) = 0 := by rw [hγ]; push_cast; simp [hγ0]
            have hs0 : ((s : ℤ) : ZMod p) = 0 := zmod_s_of_sum hr0 hrs0
            simpa [hβ] using dvd_of_zmod hs0)
        have nsq2 : ¬ IsSquare (p : ZMod q) :=
          neg_mul_sq_eq_prime (p := q) (q := p) hq4 hpq.symm
            (x := ((β : ℤ) : ZMod q)) (y := ((δ : ℤ) : ZMod q))
            (by exact add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp e1)) hδ0
        have nsq1 : ¬ IsSquare (q : ZMod p) := by
          have hp2 : p ≠ 2 := by omega
          intro hs
          have heq : (2 : ZMod p) * (q : ZMod p) = (γ / α : ZMod p) * (γ / α) := by
            have hαz : ((α : ℤ) : ZMod p) ≠ 0 := hα0
            field_simp
            simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using e2
          have : IsSquare ((2 : ZMod p) * (q : ZMod p)) := ⟨γ / α, heq⟩
          have h2 : IsSquare (2 : ZMod p) := by
            obtain ⟨t, ht⟩ := this
            obtain ⟨u, hu⟩ := hs
            have hu0 : u ≠ 0 := by
              rintro rfl
              have pq0 : (q : ZMod p) ≠ 0 := by
                intro h0
                have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
                exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)
              exact pq0 (by simp [hu])
            refine ⟨t / u, ?_⟩
            field_simp
            calc (2 : ZMod p) * u ^ 2 = (2 : ZMod p) * (u * u) := by rw [pow_two]
              _ = (2 : ZMod p) * (q : ZMod p) := by rw [← hu]
              _ = t * t := ht
              _ = t ^ 2 := by rw [pow_two]
          rcases (ZMod.exists_sq_eq_two_iff hp2).mp h2 with h' | h' <;> omega
        exact not_both_nonsquare hp8 hq8 hpq nsq1 nsq2

lemma stepAny (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q)
    {a : ℕ} {P Q c₁ : ℤ} (hc₁ : c₁ ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * p * q * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + p * q * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * q * c' ^ 2 = d' ^ 2 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hpos : 0 < P * Q := by rw [hprod]; positivity
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact stepPQ hp8 hq8 hpq hP hQ h hPQ ha hprod
    · exact stepPQ (c₁ := c₁) hp8 hq8 hpq hQ hP h (by rw [Int.gcd_comm]; exact hPQ)
        (by linarith) (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact stepPQ (c₁ := c₁) hp8 hq8 hpq (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact stepPQ (c₁ := c₁) hp8 hq8 hpq (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

/-- **Genocchi's two-prime descent**: for distinct primes `p ≡ q ≡ 3 (mod 8)`
there are no integers with `c ≠ 0` such that `a² + pq c²` and `a² - pq c²`
are both squares. -/
theorem pq_descent (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
      (a : ℤ) ^ 2 + p * q * c ^ 2 = b ^ 2 →
      (a : ℤ) ^ 2 - p * q * c ^ 2 = d ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.out.one_lt
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro c b d hc hb hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < (p : ℤ) * q * c ^ 2 := by positivity
    push_cast at hd; nlinarith [sq_nonneg d]
  by_cases hg : Int.gcd (a : ℤ) c = 1
  swap
  · obtain ⟨ℓ, hℓ, hqa, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    simp only [Int.natAbs_natCast] at hqa
    obtain ⟨a1, rfl⟩ := hqa
    obtain ⟨c1, rfl⟩ := Int.natCast_dvd.mpr hqc
    have hb2 : (ℓ : ℤ) ^ 2 ∣ b ^ 2 := by
      rw [← hb]; exact ⟨a1 ^ 2 + p * q * c1 ^ 2, by push_cast; ring⟩
    have hd2 : (ℓ : ℤ) ^ 2 ∣ d ^ 2 := by
      rw [← hd]; exact ⟨a1 ^ 2 - p * q * c1 ^ 2, by push_cast; ring⟩
    obtain ⟨b1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hb2
    obtain ⟨d1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd2
    have ha1 : a1 < ℓ * a1 := by
      have : a1 ≠ 0 := by rintro rfl; simp at ha0
      have := hℓ.one_lt
      nlinarith [Nat.pos_of_ne_zero ‹a1 ≠ 0›]
    have hℓ2 : (0 : ℤ) < (ℓ : ℤ) ^ 2 := by have := hℓ.pos; positivity
    apply IH a1 ha1 c1 b1 d1 (by rintro rfl; simp at hc)
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 + p * q * c1 ^ 2) = (ℓ : ℤ) ^ 2 * b1 ^ 2 := by
        push_cast at hb; linear_combination hb
      exact mul_left_cancel₀ hℓ2.ne' this
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 - p * q * c1 ^ 2) = (ℓ : ℤ) ^ 2 * d1 ^ 2 := by
        push_cast at hd; linear_combination hd
      exact mul_left_cancel₀ hℓ2.ne' this
  have h16 := m16_pq ((p * q : ℤ) : ZMod 16) ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16)
    (zmod16_pq hp8 hq8)
    ⟨(b : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hb⟩
    ⟨(d : ZMod 16), by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 16)) hd⟩
    (by
      rintro ⟨h1, h2⟩
      have e1 : (16 : ℤ) ∣ 8 * (a : ℤ) := dvd_of_zmod (by push_cast; exact h1)
      have e2 : (16 : ℤ) ∣ 8 * c := dvd_of_zmod (by push_cast; exact h2)
      exact not_prime_dvd_both hg (by norm_num : (1 : ℤ) < 2) (by omega) (by omega))
  obtain ⟨hA, hC⟩ := h16
  have hc4 : (16 : ℤ) ∣ 4 * c := dvd_of_zmod (by push_cast; exact hC)
  have ha_odd : ¬ (2 : ℤ) ∣ (a : ℤ) := by
    intro h2
    apply hA
    have : (16 : ℤ) ∣ 8 * (a : ℤ) := by omega
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (8 * (a : ℤ)) 16).mpr this
    push_cast at this; exact this
  obtain ⟨c₁, rfl⟩ : (2 : ℤ) ∣ c := by omega
  have hbd : (2 : ℤ) ∣ b + d := by
    apply dvd_of_zmod (n := 2)
    have e : ((b : ℤ) : ZMod 2) ^ 2 = ((d : ℤ) : ZMod 2) ^ 2 := by
      have : ((b ^ 2 : ℤ) : ZMod 2) = ((d ^ 2 + 2 * (4 * p * q * c₁ ^ 2) : ℤ) : ZMod 2) := by
        congr 1; linear_combination -hb + hd
      push_cast at this
      rw [this, show (2 : ZMod 2) = 0 from rfl]; ring
    push_cast; exact m2 _ _ e
  obtain ⟨P, hP⟩ := hbd
  set Q := b - P with hQ
  have hsum : P ^ 2 + Q ^ 2 = (a : ℤ) ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hprod : P * Q = 2 * p * q * c₁ ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hc₁ : c₁ ≠ 0 := by rintro rfl; simp at hc
  have hPQ : Int.gcd P Q = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hqP, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hP' : (ℓ : ℤ) ∣ P := Int.natCast_dvd.mpr hqP
    have hQ' : (ℓ : ℤ) ∣ Q := Int.natCast_dvd.mpr hqQ
    have hqa : (ℓ : ℤ) ∣ (a : ℤ) := by
      apply Int.Prime.dvd_pow' (k := 2) hℓ
      rw [← hsum]; exact dvd_add (dvd_pow hP' two_ne_zero) (dvd_pow hQ' two_ne_zero)
    have hℓ1 : (1 : ℤ) < ℓ := by exact_mod_cast hℓ.one_lt
    have h6 : (ℓ : ℤ) ∣ (2 * p * q) * c₁ ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hP' Q
    rcases Int.Prime.dvd_mul' hℓ h6 with h6' | hc'
    · rcases Int.Prime.dvd_mul' hℓ h6' with h2p | hqℓ
      · rcases Int.Prime.dvd_mul' hℓ h2p with h2 | hpℓ
        · have : ℓ ∣ 2 := by exact_mod_cast h2
          have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this
          subst hℓ2
          exact ha_odd (by exact_mod_cast hqa)
        · have : ℓ ∣ p := by exact_mod_cast hpℓ
          have hlp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp this
          subst hlp
          have hbq : (ℓ : ℤ) ∣ b := by
            have : b = P + Q := by rw [hQ]; ring
            rw [this]; exact dvd_add hP' hQ'
          have h9 : (ℓ : ℤ) * ℓ ∣ ℓ * (q * (2 * c₁) ^ 2) := by
            have e : (ℓ : ℤ) * (q * (2 * c₁) ^ 2) = b ^ 2 - (a : ℤ) ^ 2 := by linarith
            rw [e]
            obtain ⟨u, hu⟩ := hbq
            obtain ⟨v, hv⟩ := hqa
            exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; ring⟩
          have h10 : (ℓ : ℤ) ∣ q * (2 * c₁) ^ 2 := (mul_dvd_mul_iff_left hp0.ne').mp h9
          rcases Int.Prime.dvd_mul' hℓ h10 with hqℓ' | hc2
          · have : ℓ ∣ q := by exact_mod_cast hqℓ'
            exact hpq ((Nat.prime_dvd_prime_iff_eq hℓ hq.out).mp this)
          · exact not_prime_dvd_both hg hℓ1 hqa (Int.Prime.dvd_pow' hℓ hc2)
      · have : ℓ ∣ q := by exact_mod_cast hqℓ
        have hlq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq.out).mp this
        subst hlq
        have hbq : (ℓ : ℤ) ∣ b := by
          have : b = P + Q := by rw [hQ]; ring
          rw [this]; exact dvd_add hP' hQ'
        have h9 : (ℓ : ℤ) * ℓ ∣ ℓ * (p * (2 * c₁) ^ 2) := by
          have e : (ℓ : ℤ) * (p * (2 * c₁) ^ 2) = b ^ 2 - (a : ℤ) ^ 2 := by linarith
          rw [e]
          obtain ⟨u, hu⟩ := hbq
          obtain ⟨v, hv⟩ := hqa
          exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; ring⟩
        have h10 : (ℓ : ℤ) ∣ p * (2 * c₁) ^ 2 := (mul_dvd_mul_iff_left hq0.ne').mp h9
        rcases Int.Prime.dvd_mul' hℓ h10 with hpℓ' | hc2
        · have : ℓ ∣ p := by exact_mod_cast hpℓ'
          exact hpq ((Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp this).symm
        · exact not_prime_dvd_both hg hℓ1 hqa (Int.Prime.dvd_pow' hℓ hc2)
    · have hcℓ : (ℓ : ℤ) ∣ c₁ := Int.Prime.dvd_pow' hℓ hc'
      exact not_prime_dvd_both hg hℓ1 hqa (dvd_mul_of_dvd_right hcℓ 2)
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAny hp8 hq8 hpq hc₁ hPQ hsum hprod
  exact IH a' hlt c' b' d' hc' hb' hd'



open WeierstrassCurve

lemma finite_point_of_subset (W : Affine ℚ) (S : Set (ℚ × ℚ)) (hS : S.Finite)
    (h : ∀ x y, W.Equation x y → (x, y) ∈ S) : Finite W.Point := by
  have := hS.to_subtype
  let f : W.Point → Option S := fun P => match P with
    | .zero => none
    | .some x y hxy => some ⟨(x, y), h x y hxy.1⟩
  refine Finite.of_injective f ?_
  intro P Q hPQ
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩ <;> simp_all [f]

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

lemma no_rat_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {U V W : ℚ}
    (hV : U ^ 2 + p * q = V ^ 2) (hW : U ^ 2 - p * q = W ^ 2) : False := by
  have hU0 : (U.den : ℤ) ≠ 0 := by exact_mod_cast U.den_ne_zero
  have hV0 : (V.den : ℤ) ≠ 0 := by exact_mod_cast V.den_ne_zero
  have hW0 : (W.den : ℤ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  apply pq_descent hp8 hq8 hpq (U.num * V.den * W.den).natAbs (U.den * V.den * W.den)
    (V.num * U.den * W.den) (W.num * U.den * V.den) (mul_ne_zero (mul_ne_zero hU0 hV0) hW0)
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 + p * q * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((V.num * U.den * W.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num V]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hV
    exact_mod_cast key
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 - p * q * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((W.num * U.den * V.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num W]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hW
    exact_mod_cast key

lemma y_eq_zero_cong_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {x y : ℚ}
    (h : (cong (p * q)).Equation x y) : y = 0 := by
  rw [equation_cong] at h
  by_contra hy
  apply no_rat_pq hp8 hq8 hpq (U := (x ^ 2 + (p * q) ^ 2) / (2 * y))
    (V := (x ^ 2 + 2 * (p * q) * x - (p * q) ^ 2) / (2 * y))
    (W := (x ^ 2 - 2 * (p * q) * x - (p * q) ^ 2) / (2 * y))
  · field_simp
    linear_combination (4 * ((p : ℚ) * q)) * h
  · field_simp
    linear_combination (-4 * ((p : ℚ) * q)) * h

lemma y_eq_zero_cong_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k x y : ℚ}
    (hk : k ≠ 0) (h : (cong (p * q * k ^ 2)).Equation x y) : y = 0 := by
  have := y_eq_zero_cong_pq hp8 hq8 hpq (by
    have h' := cong_scale hk h
    have : ((p : ℚ) * q * k ^ 2) / k ^ 2 = p * q := by field_simp
    rwa [this] at h')
  exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hk)

/-- **Rank 0 for `n = pq k²`**, distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem rank_cong_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k : ℚ} (hk : k ≠ 0) :
    Module.finrank ℤ (cong (p * q * k ^ 2)).Point = 0 :=
  have := finite_cong_of (fun _ _ h => y_eq_zero_cong_pq_sq hp8 hq8 hpq hk h)
  finrank_eq_zero_of_finite _

theorem rank_cong_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    Module.finrank ℤ (cong (p * q)).Point = 0 := by
  have h := rank_cong_pq_sq hp8 hq8 hpq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

/-- **`pq k²` is not a congruent number** for distinct primes `p ≡ q ≡ 3 (mod 8)` and `k ≠ 0`. -/
theorem not_congruentNumber_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k : ℕ}
    (hk : k ≠ 0) : ¬ CongruentNumber.congruentNumber (p * q * k ^ 2) := by
  intro h
  have hn0 : p * q * k ^ 2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero) (pow_ne_zero 2 hk)
  obtain ⟨x, y, hxy, hy⟩ := point_of_congruent hn0 h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  exact hy (y_eq_zero_cong_pq_sq hp8 hq8 hpq hk' (by push_cast at hxy; exact hxy))

theorem not_congruentNumber_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ¬ CongruentNumber.congruentNumber (p * q) := by
  have h := not_congruentNumber_pq_sq hp8 hq8 hpq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

end CongruentNumberPQ
