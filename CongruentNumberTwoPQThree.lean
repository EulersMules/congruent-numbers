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

/-! # `2pq` is not a congruent number for distinct primes `p ≡ q ≡ 3 (mod 8)`

Fermat-style 2-descent. If `a² ± 2pq c²` are both squares (`c ≠ 0`, `gcd(a,c)=1`), then
`a` is odd and `P = (b+d)/2`, `Q = (b-d)/2` give a primitive Pythagorean triple with
`PQ = pq c²`.  Writing `P = r² - s²`, `Q = 2rs`, the four pairwise coprime factors
`r, s, r-s, r+s` have product `2pq·□`.  For primes `≡ 3 (mod 8)` both `-1` and `2` are
non-residues and `(q/p) = -(p/q)`.  Every placement of `p` and `q` dies either modulo `8`
or by a Legendre-symbol computation at `p` or `q`, except `r = α²`, `s = 2pq β²`, which
gives a smaller solution. -/

namespace CongruentNumberTwoPQThree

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

section single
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

end single

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma splitpq {X Y c : ℤ} (_hpq : p ≠ q) (h : IsCoprime X Y)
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

/- ## Local obstructions -/

/-- Mod 4: `D δ² - C γ² = 2s` is impossible when `C ≡ D ≡ 1 (mod 4)` and `s` is odd. -/
lemma kill4 {C D r s γ δ : ℤ} (hC : C % 4 = 1) (hD : D % 4 = 1) (hs : s % 2 = 1)
    (h1 : r - s = C * γ ^ 2) (h2 : r + s = D * δ ^ 2) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, C = 4 * c + 1 := ⟨C / 4, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = 4 * d + 1 := ⟨D / 4, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
  have e : ((4 * d + 1) * δ ^ 2 - (4 * c + 1) * γ ^ 2 : ℤ) = 4 * k + 2 := by linarith
  have e' := congrArg (Int.cast : ℤ → ZMod 4) e
  push_cast at e'
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4] at e'
  simp only [zero_mul, zero_add, one_mul] at e'
  have key : ∀ x y : ZMod 4, y ^ 2 - x ^ 2 ≠ 2 := by decide
  exact key (γ : ZMod 4) (δ : ZMod 4) e'

/-- If `X u² ≡ Y v² (mod ℓ)` with `ℓ ∤ v`, then `X Y` is a square mod `ℓ`. -/
lemma killZ {ℓ : ℕ} [Fact ℓ.Prime] {X Y u v W : ℤ} (h : X * u ^ 2 - Y * v ^ 2 = ℓ * W)
    (hv : ¬ (ℓ : ℤ) ∣ v) (hL : legendreSym ℓ (X * Y) = -1) : False := by
  rw [legendreSym.eq_neg_one_iff] at hL
  apply hL
  have hv' : ((v : ℤ) : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h' : ((X : ℤ) : ZMod ℓ) * (u : ZMod ℓ) ^ 2 = (Y : ZMod ℓ) * (v : ZMod ℓ) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod ℓ) h
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at this
    exact this
  refine ⟨(X : ZMod ℓ) * u * (v : ZMod ℓ)⁻¹, ?_⟩
  push_cast
  field_simp
  linear_combination (-(X : ZMod ℓ)) * h'

/-- An odd prime cannot divide two of `r, s, r - s, r + s` when `r, s` are coprime. -/
lemma no_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {r s x y : ℤ} (hcop : IsCoprime r s)
    (hx : (ℓ : ℤ) ∣ x) (hy : (ℓ : ℤ) ∣ y) (a b c d : ℤ) (h1 : 2 * r = a * x + b * y)
    (h2 : 2 * s = c * x + d * y) : False := by
  have hr : (ℓ : ℤ) ∣ 2 * r := h1 ▸ dvd_add (hx.mul_left a) (hy.mul_left b)
  have hs : (ℓ : ℤ) ∣ 2 * s := h2 ▸ dvd_add (hx.mul_left c) (hy.mul_left d)
  have h2' : ¬ (ℓ : ℤ) ∣ 2 := by
    intro h
    have : ℓ ∣ 2 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this)
  have hr' := (Int.Prime.dvd_mul' hℓ hr).resolve_left h2'
  have hs' := (Int.Prime.dvd_mul' hℓ hs).resolve_left h2'
  have := hcop.isUnit_of_dvd' hr' hs'
  rw [Int.isUnit_iff] at this
  have := hℓ.two_le
  omega

/-- Mod 8: with `s` odd, `D δ² - C γ² = 2 B β²` forces `D - C - 2B ≡ 0 (mod 8)`. -/
lemma kill8 {C D B r s γ δ β : ℤ} (hcd : ((D - C - 2 * B : ℤ) : ZMod 8) ≠ 0) (hs : s % 2 = 1)
    (hr : r % 2 = 0) (h1 : r - s = C * γ ^ 2) (h2 : r + s = D * δ ^ 2) (h3 : s = B * β ^ 2) :
    False := by
  have oddsq : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 := by decide
  have hodd : ∀ {F K x : ℤ}, F % 2 = 1 → F = K * x ^ 2 → ∃ y, x = 2 * y + 1 := by
    intro F K x hF hx
    refine ⟨x / 2, ?_⟩
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
      have : F = 2 * (2 * K * k ^ 2) := by rw [hx]; ring
      omega
    · omega
  obtain ⟨g, rfl⟩ := hodd (by omega) h1
  obtain ⟨d, rfl⟩ := hodd (by omega) h2
  obtain ⟨b, rfl⟩ := hodd hs h3
  have e : D * (2 * d + 1) ^ 2 - C * (2 * g + 1) ^ 2 - 2 * (B * (2 * b + 1) ^ 2) = 0 := by
    linarith
  have e' := congrArg (Int.cast : ℤ → ZMod 8) e
  push_cast at e'
  rw [oddsq, oddsq, oddsq] at e'
  apply hcd
  push_cast
  linear_combination e'

section chars
variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma leg_two (h8 : ℓ % 8 = 3) : legendreSym ℓ 2 = -1 := by
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]; rfl

lemma leg_neg_one (h8 : ℓ % 8 = 3) : legendreSym ℓ (-1) = -1 := by
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four (by omega)]

end chars

lemma leg_pq_cases (hpq : p ≠ q) : legendreSym p q = 1 ∨ legendreSym p q = -1 := by
  apply legendreSym.eq_one_or_neg_one
  intro h
  have h' : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have : p ∣ q := by exact_mod_cast h'
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp this)

lemma leg_qp (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    legendreSym q p = -legendreSym p q :=
  legendreSym.quadratic_reciprocity_three_mod_four (by omega) (by omega)

lemma natCast_eight (h8 : p % 8 = 3) : (p : ZMod 8) = 3 := by
  rw [← ZMod.natCast_mod p 8, h8]; rfl


set_option maxHeartbeats 4000000 in
/-- Descent step for `n = 2pq`, `p ≠ q` both `≡ 3 (mod 8)`. -/
lemma step2pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {a : ℕ} {P Q c : ℤ}
    (hc : c ≠ 0) (hP : 0 < P) (hQ : 0 < Q)
    (hPodd : P % 2 = 1) (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = p * q * c ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + 2 * p * q * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - 2 * p * q * c' ^ 2 = d' ^ 2 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hP8 : (p : ZMod 8) = 3 := natCast_eight hp8
  have hQ8 : (q : ZMod 8) = 3 := natCast_eight hq8
  have ha0 : (0 : ℤ) < a := by
    have : (0 : ℤ) < (a : ℤ) ^ 2 := by rw [← ha]; positivity
    rcases (Nat.cast_nonneg a : (0:ℤ) ≤ a).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  have ht : PythagoreanTriple P Q a := by unfold PythagoreanTriple; linear_combination ha
  obtain ⟨r, s, h1, h2, h3, h4, hpar, h6⟩ := ht.coprime_classification' hPQ hPodd ha0
  have hrs : 0 < r * s := by rw [h2] at hQ; linarith
  have hr : 0 < r := lt_of_le_of_ne h6 (by rintro rfl; simp at hrs)
  have hs : 0 < s := pos_of_mul_pos_right hrs hr.le
  have hcop : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have hrms : 0 < r - s := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ r + s); linarith
  have hsum_pos : 0 < r + s := by nlinarith
  have hodd : (r + s) % 2 = 1 := by omega
  have hsa : IsCoprime (r - s) (r + s) := isCoprime_sub_add hcop hodd
  have hPrs : IsCoprime (r * s) P := by rw [h1]; exact (coprime_diff_sq_mul hcop).symm
  have hc2 : (2 : ℤ) ∣ c := by
    have hd2 : (2 : ℤ) ∣ p * q * c ^ 2 := ⟨P * r * s, by rw [← hprod, h2]; ring⟩
    rcases Int.prime_two.dvd_mul.mp hd2 with h | h
    · rcases Int.prime_two.dvd_mul.mp h with h' | h' <;> omega
    · exact Int.prime_two.dvd_of_dvd_pow h
  obtain ⟨c₁, rfl⟩ := hc2
  have hkey : P * (r * s) = 2 * p * q * c₁ ^ 2 := by rw [h2] at hprod; linarith
  have hP' : P = (r - s) * (r + s) := by rw [h1]; ring
  rcases hpar with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩
  · exfalso
    obtain ⟨r', hr_eq⟩ : (2 : ℤ) ∣ r := by omega
    have hr' : 0 < r' := by linarith [hr_eq]
    have hcop' : IsCoprime r' s := by
      rw [hr_eq] at hcop; exact hcop.of_mul_left_right
    have hk : (r' * s) * P = p * q * c₁ ^ 2 := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from two_ne_zero)
      calc 2 * (r' * s * P) = P * ((2 * r') * s) := by ring
        _ = P * (r * s) := by rw [hr_eq]
        _ = 2 * p * q * c₁ ^ 2 := hkey
        _ = 2 * (p * q * c₁ ^ 2) := by ring
    have hX : IsCoprime (r' * s) P := by
      have := hPrs
      rw [hr_eq, show 2 * r' * s = 2 * (r' * s) by ring] at this
      exact this.of_mul_left_right
    rcases splitpq hpq hX hk (by positivity) hP with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · rw [hP'] at hf
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop' he hr' hs
      rcases splitpq hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((p:ℤ) * q)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * q)) (D := 1) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := (q:ℤ)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := (p:ℤ)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hP'] at hf
      rcases splitpq hpq hcop' he hr' hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := ((p:ℤ) * q))
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := (q:ℤ))
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := (p:ℤ))
          (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hP'] at hf
      rcases splitp (p := p) hcop' he hr' hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (q:ℤ)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := α)
              (W := (1 * (1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := s) (y := r)
                ⟨(1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (0) (2) (2) (0) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := α)
              (W := (1 * (1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := s) (y := r)
                ⟨(1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (0) (2) (2) (0) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := ((-1) * 1)) (u := γ) (v := β)
              (W := (1 * (2 * 1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
                ⟨(2 * 1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := 1) (u := δ) (v := β)
              (W := (1 * (2 * 1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
                ⟨(2 * 1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hP'] at hf
      rcases splitp (p := q) hcop' he hr' hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (p:ℤ)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := (2 * 1)) (Y := (q:ℤ)) (u := α) (v := β)
              (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
                ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨((q:ℤ)), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (2) (2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := q) (X := 1) (Y := (2 * 1)) (u := δ) (v := α)
              (W := (1 * (1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hq.out (by omega) hcop (x := s) (y := r)
                ⟨(1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (0) (2) (2) (0) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := q) (X := (p:ℤ)) (Y := 1) (u := δ) (v := β)
              (W := (1 * (2 * 1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hq.out (by omega) hcop (x := r) (y := s)
                ⟨(2 * 1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := (2 * (q:ℤ))) (Y := ((-1) * 1)) (u := α) (v := β)
              (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hr_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hr_eq]⟩)
                (2) (-2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
  · obtain ⟨s', hs_eq⟩ : (2 : ℤ) ∣ s := by omega
    have hs' : 0 < s' := by linarith [hs_eq]
    have hcop' : IsCoprime r s' := by
      rw [hs_eq] at hcop; exact hcop.of_mul_right_right
    have hk : (r * s') * P = p * q * c₁ ^ 2 := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from two_ne_zero)
      calc 2 * (r * s' * P) = P * (r * (2 * s')) := by ring
        _ = P * (r * s) := by rw [hs_eq]
        _ = 2 * p * q * c₁ ^ 2 := hkey
        _ = 2 * (p * q * c₁ ^ 2) := by ring
    have hX : IsCoprime (r * s') P := by
      have := hPrs
      rw [hs_eq, show r * (2 * s') = 2 * (r * s') by ring] at this
      exact this.of_mul_left_right
    rcases splitpq hpq hX hk (by positivity) hP with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · rw [hP'] at hf
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop' he hr hs'
      rcases splitpq hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
      · exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := γ) (v := α)
            (W := (-1 * ((q:ℤ) * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := r)
              ⟨((q:ℤ) * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (0) (2) (2) (-2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := γ) (v := α)
            (W := (-1 * ((q:ℤ) * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := r)
              ⟨((q:ℤ) * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (0) (2) (2) (-2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := α) (v := β)
            (W := (1 * ((q:ℤ) * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨((q:ℤ) * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := α) (v := β)
            (W := (1 * ((q:ℤ) * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨((q:ℤ) * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := α) (v := β)
            (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := α) (v := β)
            (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := (2 * 1)) (u := γ) (v := α)
            (W := (-1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := r)
              ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (0) (2) (2) (-2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := q) (X := 1) (Y := (2 * 1)) (u := α) (v := β)
            (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hq.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
    · rw [hP'] at hf
      rcases splitpq hpq hcop' he hr hs' with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        refine ⟨α.natAbs, β, δ, γ, ?_, ?_, ?_, ?_⟩
        · have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
          have h0' : r ≤ r ^ 2 := Int.le_self_sq r
          have hs2 : 0 < s ^ 2 := by positivity
          have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
          have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
          exact_mod_cast this
        · rintro rfl; simp at hβ; omega
        · rw [Int.natAbs_sq]
          have h' : (α : ℤ) ^ 2 + 2 * p * q * β ^ 2 = r + 2 * s' := by rw [hα, hβ]; ring
          linarith [h', hs_eq, hδ]
        · rw [Int.natAbs_sq]
          have h' : (α : ℤ) ^ 2 - 2 * p * q * β ^ 2 = r - 2 * s' := by rw [hα, hβ]; ring
          linarith [h', hs_eq, hγ]
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := β)
            (W := (1 * ((q:ℤ) * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨((q:ℤ) * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := β)
            (W := (1 * ((q:ℤ) * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨((q:ℤ) * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := p) (X := 1) (Y := (2 * (q:ℤ))) (u := δ) (v := β)
            (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * (q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (2 * (q:ℤ)))) (u := γ) (v := β)
            (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * (q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        rcases leg_pq_cases hpq with he | he
        · exact killZ (ℓ := q) (X := 1) (Y := ((-1) * (2 * (p:ℤ)))) (u := γ) (v := β)
            (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hq.out (by omega) hcop (x := r) (y := s)
              ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(2 * (p:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
        · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := 1) (u := α) (v := γ)
            (W := (1 * (2 * 1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
            (fun h => no_two hp.out (by omega) hcop (x := s) (y := (r - s))
              ⟨(2 * 1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
              (2) (2) (2) (0) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
    · rw [hP'] at hf
      rcases splitp (p := p) hcop' he hr hs' with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := q) (X := 1) (Y := ((-1) * (2 * (p:ℤ)))) (u := α) (v := β)
              (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hq.out (by omega) hcop (x := (r + s)) (y := s)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * (p:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (-2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := 1) (u := δ) (v := α)
              (W := (1 * (2 * 1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := s) (y := r)
                ⟨(2 * 1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (2) (0) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := q) (X := 1) (Y := (2 * 1)) (u := δ) (v := α)
              (W := (-1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hq.out (by omega) hcop (x := (r - s)) (y := r)
                ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (-2) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := 1) (Y := (q:ℤ)) (u := α) (v := γ)
              (W := (1 * (2 * 1 * β ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := s) (y := (r - s))
                ⟨(2 * 1 * β ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨((q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (2) (2) (0) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := (2 * 1)) (u := δ) (v := β)
              (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
                ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := q) (X := 1) (Y := (2 * (p:ℤ))) (u := γ) (v := α)
              (W := (-1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hq.out (by omega) hcop (x := (r + s)) (y := r)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨((p:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (2) (-2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := β)
              (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
                ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := β)
              (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
                ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
    · rw [hP'] at hf
      rcases splitp (p := q) hcop' he hr hs' with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := γ) (v := α)
              (W := (-1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := r)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (2) (-2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (2 * (q:ℤ)))) (u := α) (v := β)
              (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * (q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (-2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * (q:ℤ))) (u := α) (v := β)
              (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
                ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * (q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * 1)) (u := δ) (v := α)
              (W := (-1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := r)
                ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (-2) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := 1) (Y := (2 * (q:ℤ))) (u := γ) (v := α)
              (W := (-1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := r)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨((q:ℤ)), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (0) (2) (2) (-2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := ((-1) * (2 * 1))) (u := α) (v := β)
              (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
                ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (-2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
        · exfalso
          rcases leg_pq_cases hpq with he | he
          · exact killZ (ℓ := p) (X := (q:ℤ)) (Y := (2 * 1)) (u := α) (v := β)
              (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
                ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (2) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hp8, leg_neg_one hp8, legendreSym.at_one, he] <;> norm_num)
          · exact killZ (ℓ := q) (X := 1) (Y := (2 * 1)) (u := δ) (v := β)
              (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ, hs_eq])
              (fun h => no_two hq.out (by omega) hcop (x := r) (y := s)
                ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩
                ((dvd_pow h two_ne_zero).trans ⟨(2 * 1), by linarith [hα, hβ, hγ, hδ, hs_eq]⟩)
                (2) (0) (0) (2) (by ring) (by ring))
              (by simp only [legendreSym.mul, leg_two hq8, leg_neg_one hq8, legendreSym.at_one, leg_qp hp8 hq8, he] <;> norm_num)

theorem t16 : ∀ A C : ZMod 16, (∃ B : ZMod 16, A ^ 2 + 2 * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - 2 * C ^ 2 = D ^ 2) → ¬ (8 * A = 0 ∧ 8 * C = 0) → 8 * A ≠ 0 := by
  decide

/-- For `p ≡ q ≡ 3 (mod 8)` one has `2pq ≡ 2 (mod 16)`. -/
lemma two_pq_mod_16 (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    (2 : ZMod 16) * (p : ZMod 16) * (q : ZMod 16) = 2 := by
  have hp' : p % 16 = 3 ∨ p % 16 = 11 := by omega
  have hq' : q % 16 = 3 ∨ q % 16 = 11 := by omega
  have ep : (p : ZMod 16) = ((p % 16 : ℕ) : ZMod 16) := (ZMod.natCast_mod p 16).symm
  have eq : (q : ZMod 16) = ((q % 16 : ℕ) : ZMod 16) := (ZMod.natCast_mod q 16).symm
  rw [ep, eq]
  rcases hp' with h | h <;> rcases hq' with h' | h' <;> rw [h, h'] <;> decide

lemma stepAny2pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {a : ℕ} {P Q c : ℤ} (hc : c ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = p * q * c ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + 2 * p * q * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - 2 * p * q * c' ^ 2 = d' ^ 2 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hpos : 0 < P * Q := by
    rw [hprod]
    have := sq_pos_of_ne_zero hc
    positivity
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact step2pq hp8 hq8 hpq hc hP hQ h hPQ ha hprod
    · exact step2pq (c := c) hp8 hq8 hpq hc hQ hP h (by rw [Int.gcd_comm]; exact hPQ) (by linarith)
        (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact step2pq (c := c) hp8 hq8 hpq hc (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact step2pq (c := c) hp8 hq8 hpq hc (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

/-- **Descent for `n = 2pq`, `p ≡ q ≡ 3 (mod 8)`**: there are no integers with `c ≠ 0`
such that `a² + 2pq c²` and `a² - 2pq c²` are both squares. -/
theorem two_pq_descent (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
    (a : ℤ) ^ 2 + 2 * p * q * c ^ 2 = b ^ 2 →
    (a : ℤ) ^ 2 - 2 * p * q * c ^ 2 = d ^ 2 → False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro c b d hc hb hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < (2 : ℤ) * p * q * c ^ 2 := by positivity
    push_cast at hd; nlinarith [sq_nonneg d]
  by_cases hg : Int.gcd (a : ℤ) c = 1
  swap
  · obtain ⟨ℓ, hℓ, hℓa, hℓc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    simp only [Int.natAbs_natCast] at hℓa
    obtain ⟨a1, rfl⟩ := hℓa
    obtain ⟨c1, rfl⟩ := Int.natCast_dvd.mpr hℓc
    have hb2 : (ℓ : ℤ) ^ 2 ∣ b ^ 2 := by
      rw [← hb]; exact ⟨a1 ^ 2 + 2 * p * q * c1 ^ 2, by push_cast; ring⟩
    have hd2 : (ℓ : ℤ) ^ 2 ∣ d ^ 2 := by
      rw [← hd]; exact ⟨a1 ^ 2 - 2 * p * q * c1 ^ 2, by push_cast; ring⟩
    obtain ⟨b1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hb2
    obtain ⟨d1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd2
    have ha1 : a1 < ℓ * a1 := by
      have : a1 ≠ 0 := by rintro rfl; simp at ha0
      have := hℓ.one_lt
      nlinarith [Nat.pos_of_ne_zero ‹a1 ≠ 0›]
    have hℓ2 : (0 : ℤ) < (ℓ : ℤ) ^ 2 := by have := hℓ.pos; positivity
    apply IH a1 ha1 c1 b1 d1 (by rintro rfl; simp at hc)
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 + 2 * p * q * c1 ^ 2) = (ℓ : ℤ) ^ 2 * b1 ^ 2 := by
        push_cast at hb; linear_combination hb
      exact mul_left_cancel₀ hℓ2.ne' this
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 - 2 * p * q * c1 ^ 2) = (ℓ : ℤ) ^ 2 * d1 ^ 2 := by
        push_cast at hd; linear_combination hd
      exact mul_left_cancel₀ hℓ2.ne' this
  have hb16 : (((a : ℤ) : ZMod 16) ^ 2 + 2 * ((c : ℤ) : ZMod 16) ^ 2) =
      ((b : ℤ) : ZMod 16) ^ 2 := by
    have : (((a : ℤ) ^ 2 + 2 * p * q * c ^ 2 : ℤ) : ZMod 16) = ((b ^ 2 : ℤ) : ZMod 16) :=
      congrArg (fun z : ℤ => (z : ZMod 16)) hb
    push_cast at this
    rwa [two_pq_mod_16 hp8 hq8] at this
  have hd16 : (((a : ℤ) : ZMod 16) ^ 2 - 2 * ((c : ℤ) : ZMod 16) ^ 2) =
      ((d : ℤ) : ZMod 16) ^ 2 := by
    have : (((a : ℤ) ^ 2 - 2 * p * q * c ^ 2 : ℤ) : ZMod 16) = ((d ^ 2 : ℤ) : ZMod 16) :=
      congrArg (fun z : ℤ => (z : ZMod 16)) hd
    push_cast at this
    rwa [two_pq_mod_16 hp8 hq8] at this
  have hA := t16 ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16) ⟨(b : ZMod 16), hb16⟩
    ⟨(d : ZMod 16), hd16⟩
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
      have : ((b ^ 2 : ℤ) : ZMod 2) = ((d ^ 2 + 2 * (2 * p * q * c ^ 2) : ℤ) : ZMod 2) := by
        congr 1; linear_combination -hb + hd
      push_cast at this
      rw [this, show (2 : ZMod 2) = 0 from rfl]; ring
    push_cast; exact m2 _ _ e
  obtain ⟨P, hP⟩ := hbd
  set Q := b - P with hQ
  have hsum : P ^ 2 + Q ^ 2 = (a : ℤ) ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hprod : P * Q = p * q * c ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hPQ : Int.gcd P Q = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hℓP, hℓQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hP' : (ℓ : ℤ) ∣ P := Int.natCast_dvd.mpr hℓP
    have hQ' : (ℓ : ℤ) ∣ Q := Int.natCast_dvd.mpr hℓQ
    have hℓa : (ℓ : ℤ) ∣ (a : ℤ) := by
      apply Int.Prime.dvd_pow' (k := 2) hℓ
      rw [← hsum]; exact dvd_add (dvd_pow hP' two_ne_zero) (dvd_pow hQ' two_ne_zero)
    have hℓ1 : (1 : ℤ) < ℓ := by exact_mod_cast hℓ.one_lt
    have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    have hℓb : (ℓ : ℤ) ∣ b := by
      have : b = P + Q := by rw [hQ]; ring
      rw [this]; exact dvd_add hP' hQ'
    have hsq : (ℓ : ℤ) * ℓ ∣ 2 * p * q * c ^ 2 := by
      have e : (2 * p * q * c ^ 2 : ℤ) = b ^ 2 - (a : ℤ) ^ 2 := by linarith
      rw [e]
      obtain ⟨u, hu⟩ := hℓb
      obtain ⟨v, hv⟩ := hℓa
      exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; ring⟩
    have h6 : (ℓ : ℤ) ∣ p * q * c ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hP' Q
    -- `ℓ` divides `p`, `q` or `c`
    have hℓc : (ℓ : ℤ) ∣ c := by
      rcases Int.Prime.dvd_mul' hℓ h6 with hpq' | hc'
      · -- `ℓ ∣ p q`: then `ℓ = p` or `ℓ = q`, and `ℓ² ∣ 2pq c²` forces `ℓ ∣ c`.
        have h2ℓ : ¬ (ℓ : ℤ) ∣ 2 := by
          intro h2
          have : ℓ ∣ 2 := by exact_mod_cast h2
          have : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this
          subst this
          exact ha_odd (by exact_mod_cast hℓa)
        rcases Int.Prime.dvd_mul' hℓ hpq' with hp' | hq'
        · have : ℓ ∣ p := by exact_mod_cast hp'
          have hℓp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp this
          subst hℓp
          have h10 : (ℓ : ℤ) ∣ 2 * q * c ^ 2 :=
            (mul_dvd_mul_iff_left hℓpos.ne').mp (by
              obtain ⟨w, hw⟩ := hsq; exact ⟨w, by linarith⟩)
          rcases Int.Prime.dvd_mul' hℓ h10 with h | h
          · rcases Int.Prime.dvd_mul' hℓ h with h' | h'
            · exact absurd h' h2ℓ
            · have : ℓ ∣ q := by exact_mod_cast h'
              exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hq.out).mp this) hpq
          · exact Int.Prime.dvd_pow' hℓ h
        · have : ℓ ∣ q := by exact_mod_cast hq'
          have hℓq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq.out).mp this
          subst hℓq
          have h10 : (ℓ : ℤ) ∣ 2 * p * c ^ 2 :=
            (mul_dvd_mul_iff_left hℓpos.ne').mp (by
              obtain ⟨w, hw⟩ := hsq; exact ⟨w, by linarith⟩)
          rcases Int.Prime.dvd_mul' hℓ h10 with h | h
          · rcases Int.Prime.dvd_mul' hℓ h with h' | h'
            · exact absurd h' h2ℓ
            · have : ℓ ∣ p := by exact_mod_cast h'
              exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hp.out).mp this).symm hpq
          · exact Int.Prime.dvd_pow' hℓ h
      · exact Int.Prime.dvd_pow' hℓ hc'
    exact not_prime_dvd_both hg hℓ1 hℓa hℓc
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAny2pq hp8 hq8 hpq hc hPQ hsum hprod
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



lemma no_rat_two_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {U V W : ℚ}
    (hV : U ^ 2 + 2 * p * q = V ^ 2) (hW : U ^ 2 - 2 * p * q = W ^ 2) : False := by
  have hU0 : (U.den : ℤ) ≠ 0 := by exact_mod_cast U.den_ne_zero
  have hV0 : (V.den : ℤ) ≠ 0 := by exact_mod_cast V.den_ne_zero
  have hW0 : (W.den : ℤ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  apply two_pq_descent hp8 hq8 hpq (U.num * V.den * W.den).natAbs (U.den * V.den * W.den)
    (V.num * U.den * W.den) (W.num * U.den * V.den) (mul_ne_zero (mul_ne_zero hU0 hV0) hW0)
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 + 2 * p * q * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((V.num * U.den * W.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num V]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hV
    exact_mod_cast key
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 - 2 * p * q * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((W.num * U.den * V.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num W]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hW
    exact_mod_cast key

lemma y_eq_zero_cong_two_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {x y : ℚ}
    (h : (cong (2 * p * q)).Equation x y) : y = 0 := by
  rw [equation_cong] at h
  by_contra hy
  apply no_rat_two_pq hp8 hq8 hpq (U := (x ^ 2 + (2 * p * q) ^ 2) / (2 * y))
    (V := (x ^ 2 + 2 * (2 * p * q) * x - (2 * p * q) ^ 2) / (2 * y))
    (W := (x ^ 2 - 2 * (2 * p * q) * x - (2 * p * q) ^ 2) / (2 * y))
  · field_simp
    linear_combination (4 * (2 * (p : ℚ) * q)) * h
  · field_simp
    linear_combination (-4 * (2 * (p : ℚ) * q)) * h

lemma y_eq_zero_cong_two_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k x y : ℚ} (hk : k ≠ 0)
    (h : (cong (2 * p * q * k ^ 2)).Equation x y) : y = 0 := by
  have := y_eq_zero_cong_two_pq hp8 hq8 hpq (by
    have h' := cong_scale hk h
    -- cong (2pq k² / k²) = cong (2pq)
    have : 2 * (p : ℚ) * q * k ^ 2 / k ^ 2 = 2 * p * q := by field_simp
    rwa [this] at h')
  exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hk)

/-- **Rank 0 for `n = 2pq k²`, distinct primes `p ≡ q ≡ 3 (mod 8)`**: `E(ℚ) = {O, (0,0), (±2pq k², 0)}`. -/
theorem rank_cong_two_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k : ℚ} (hk : k ≠ 0) :
    Module.finrank ℤ (cong (2 * p * q * k ^ 2)).Point = 0 :=
  have := finite_cong_of (fun _ _ h => y_eq_zero_cong_two_pq_sq hp8 hq8 hpq hk h)
  finrank_eq_zero_of_finite _

theorem rank_cong_two_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    Module.finrank ℤ (cong (2 * p * q)).Point = 0 := by
  have h := rank_cong_two_pq_sq hp8 hq8 hpq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

/-- **`2pq k²` is not a congruent number** for distinct primes `p ≡ q ≡ 3 (mod 8)` and `k ≠ 0`. -/
theorem not_congruentNumber_two_pq_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) {k : ℕ} (hk : k ≠ 0) :
    ¬ CongruentNumber.congruentNumber (2 * p * q * k ^ 2) := by
  intro h
  have hn0 : 2 * p * q * k ^ 2 ≠ 0 := by
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero hp.out.ne_zero) hq.out.ne_zero) (pow_ne_zero 2 hk)
  obtain ⟨x, y, hxy, hy⟩ := point_of_congruent hn0 h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  exact hy (y_eq_zero_cong_two_pq_sq hp8 hq8 hpq hk' (by push_cast at hxy; exact hxy))

/-- If `p ≠ q` are primes with `p ≡ q ≡ 3 (mod 8)`, then `2pq` is not a congruent number. -/
theorem not_congruentNumber_two_pq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ¬ CongruentNumber.congruentNumber (2 * p * q) := by
  have h := not_congruentNumber_two_pq_sq hp8 hq8 hpq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

end CongruentNumberTwoPQThree
