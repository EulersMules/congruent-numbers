import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

/-! # `pqt` is not a congruent number for primes `p ≡ 3`, `q ≡ 3`, `t ≡ 3 (mod 8)`
with `(p/q) = -1`, `(p/t) = -1`, `(q/t) = -1`

Fermat-style 2-descent. If `a² ± pqt c²` are both squares (`c ≠ 0`, `gcd(a,c)=1`), then
`a` is odd, `4 ∣ c`, and the associated primitive Pythagorean triple has `PQ = 2pqt c₁²`.
Writing `P = r² - s²`, `Q = 2rs`, the four pairwise coprime factors `r, s, r-s, r+s` have
product `pqt·□`. Every placement of `p`, `q`, `t` dies either modulo `8` or by a
Legendre-symbol computation, except `r = α²`, `s = pqt β²`, which gives a smaller solution. -/

namespace CongruentNumberIskraThree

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


/-- Mod 8: with `r` odd and `s` even, `C γ² + D δ² = 2 A α²` forces `C + D - 2A ≡ 0 (mod 8)`. -/
lemma kill8s {C D A r s γ δ α : ℤ} (hcd : ((C + D - 2 * A : ℤ) : ZMod 8) ≠ 0) (hr : r % 2 = 1)
    (hs : s % 2 = 0) (h1 : r - s = C * γ ^ 2) (h2 : r + s = D * δ ^ 2) (h3 : r = A * α ^ 2) :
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
  obtain ⟨a, rfl⟩ := hodd hr h3
  have e : C * (2 * g + 1) ^ 2 + D * (2 * d + 1) ^ 2 - 2 * (A * (2 * a + 1) ^ 2) = 0 := by
    linarith
  have e' := congrArg (Int.cast : ℤ → ZMod 8) e
  push_cast at e'
  rw [oddsq, oddsq, oddsq] at e'
  apply hcd
  push_cast
  linear_combination e'


set_option maxRecDepth 10000 in
theorem m16 : ∀ Pm A C : ZMod 16, (Pm = 3 ∨ Pm = 11) →
    (∃ B : ZMod 16, A ^ 2 + Pm * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - Pm * C ^ 2 = D ^ 2) → ¬ (8 * A = 0 ∧ 8 * C = 0) →
    8 * A ≠ 0 ∧ 4 * C = 0 := by decide

/-- Mod 8: if `F = X u²`, `G = Y v²` are odd, `F + G = 2w` and `w = K x²` is even with `K` odd,
then `X + Y ≡ 0 (mod 8)`. -/
lemma kill8e {X Y K F G w u v x : ℤ} (hcd : ((X + Y : ℤ) : ZMod 8) ≠ 0)
    (hK : ((K : ℤ) : ZMod 8) * 4 = 4) (hF : F % 2 = 1) (hG : G % 2 = 1) (hw : w % 2 = 0)
    (h1 : F = X * u ^ 2) (h2 : G = Y * v ^ 2) (h3 : w = K * x ^ 2) (h : F + G = 2 * w) :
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
  obtain ⟨g, rfl⟩ := hodd hF h1
  obtain ⟨d, rfl⟩ := hodd hG h2
  obtain ⟨t, rfl⟩ : ∃ t, w = 2 * t := ⟨w / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have e : X * (2 * g + 1) ^ 2 + Y * (2 * d + 1) ^ 2 = 2 * (K * (2 * k) ^ 2) := by linarith
    have e' := congrArg (Int.cast : ℤ → ZMod 8) e
    push_cast at e'
    rw [oddsq, oddsq] at e'
    have key : ∀ K k : ZMod 8, 2 * (K * (2 * k) ^ 2) = 0 := by decide
    apply hcd; push_cast; rw [key] at e'; linear_combination e'
  · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    have e' := congrArg (Int.cast : ℤ → ZMod 8) h3
    push_cast at e'
    rw [oddsq] at e'
    have key : ∀ K t : ZMod 8, 2 * t = K * 1 → K * 4 = 4 → False := by decide
    exact key _ _ e' hK

section chars
variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma leg_two_one (h8 : ℓ % 8 = 1) : legendreSym ℓ 2 = 1 := by
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]; rfl

lemma leg_two_three (h8 : ℓ % 8 = 3) : legendreSym ℓ 2 = -1 := by
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]; rfl

lemma leg_two_five (h8 : ℓ % 8 = 5) : legendreSym ℓ 2 = -1 := by
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]; rfl

lemma leg_two_seven (h8 : ℓ % 8 = 7) : legendreSym ℓ 2 = 1 := by
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]; rfl

lemma leg_neg_one_one (h4 : ℓ % 4 = 1) : legendreSym ℓ (-1) = 1 := by
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_one_mod_four h4]

lemma leg_neg_one (h4 : ℓ % 4 = 3) : legendreSym ℓ (-1) = -1 := by
  rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four h4]

end chars

/-! ## Generic descent for odd squarefree `n ≡ 3 (mod 8)` -/

section oddframework

lemma stepAnyG {n : ℕ}
    (step : ∀ {a : ℕ} {P Q c₁ : ℤ}, 0 < P → 0 < Q → P % 2 = 1 → Int.gcd P Q = 1 →
      (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2 → P * Q = 2 * (n : ℤ) * c₁ ^ 2 →
      ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
        (a' : ℤ) ^ 2 + n * c' ^ 2 = b' ^ 2 ∧ (a' : ℤ) ^ 2 - n * c' ^ 2 = d' ^ 2)
    (hn : 0 < n) {a : ℕ} {P Q c₁ : ℤ} (hc₁ : c₁ ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = 2 * (n : ℤ) * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + n * c' ^ 2 = b' ^ 2 ∧ (a' : ℤ) ^ 2 - n * c' ^ 2 = d' ^ 2 := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hc2 : 0 < c₁ ^ 2 := by positivity
  have hpos : 0 < P * Q := by rw [hprod]; exact mul_pos (mul_pos two_pos hn0) hc2
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact step hP hQ h hPQ ha hprod
    · exact step (c₁ := c₁) hQ hP h (by rw [Int.gcd_comm]; exact hPQ)
        (by linarith) (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact step (c₁ := c₁) (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact step (c₁ := c₁) (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

/-- Fermat descent for a squarefree `n ≡ 3 (mod 8)`, given the Pythagorean descent step. -/
theorem odd_descent {n : ℕ} (hn16 : ((n : ℤ) : ZMod 16) = 3 ∨ ((n : ℤ) : ZMod 16) = 11)
    (hsf : Squarefree n)
    (step : ∀ {a : ℕ} {P Q c₁ : ℤ}, 0 < P → 0 < Q → P % 2 = 1 → Int.gcd P Q = 1 →
      (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2 → P * Q = 2 * (n : ℤ) * c₁ ^ 2 →
      ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
        (a' : ℤ) ^ 2 + n * c' ^ 2 = b' ^ 2 ∧ (a' : ℤ) ^ 2 - n * c' ^ 2 = d' ^ 2) :
    ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
      (a : ℤ) ^ 2 + n * c ^ 2 = b ^ 2 → (a : ℤ) ^ 2 - n * c ^ 2 = d ^ 2 → False := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact not_squarefree_zero hsf)
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro c b d hc hb hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : 0 < (n : ℤ) * c ^ 2 := by positivity
    push_cast at hd; nlinarith [sq_nonneg d]
  by_cases hg : Int.gcd (a : ℤ) c = 1
  swap
  · obtain ⟨ℓ, hℓ, hqa, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    simp only [Int.natAbs_natCast] at hqa
    obtain ⟨a1, rfl⟩ := hqa
    obtain ⟨c1, rfl⟩ := Int.natCast_dvd.mpr hqc
    have hb2 : (ℓ : ℤ) ^ 2 ∣ b ^ 2 := by
      rw [← hb]; exact ⟨a1 ^ 2 + n * c1 ^ 2, by push_cast; ring⟩
    have hd2 : (ℓ : ℤ) ^ 2 ∣ d ^ 2 := by
      rw [← hd]; exact ⟨a1 ^ 2 - n * c1 ^ 2, by push_cast; ring⟩
    obtain ⟨b1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hb2
    obtain ⟨d1, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd2
    have ha1 : a1 < ℓ * a1 := by
      have : a1 ≠ 0 := by rintro rfl; simp at ha0
      have := hℓ.one_lt
      nlinarith [Nat.pos_of_ne_zero ‹a1 ≠ 0›]
    have hℓ2 : (0 : ℤ) < (ℓ : ℤ) ^ 2 := by have := hℓ.pos; positivity
    apply IH a1 ha1 c1 b1 d1 (by rintro rfl; simp at hc)
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 + n * c1 ^ 2) = (ℓ : ℤ) ^ 2 * b1 ^ 2 := by
        push_cast at hb; linear_combination hb
      exact mul_left_cancel₀ hℓ2.ne' this
    · have : (ℓ : ℤ) ^ 2 * ((a1 : ℤ) ^ 2 - n * c1 ^ 2) = (ℓ : ℤ) ^ 2 * d1 ^ 2 := by
        push_cast at hd; linear_combination hd
      exact mul_left_cancel₀ hℓ2.ne' this
  have h16 := m16 ((n : ℤ) : ZMod 16) ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16) hn16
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
      have : ((b ^ 2 : ℤ) : ZMod 2) = ((d ^ 2 + 2 * (4 * n * c₁ ^ 2) : ℤ) : ZMod 2) := by
        congr 1; linear_combination -hb + hd
      push_cast at this
      rw [this, show (2 : ZMod 2) = 0 from rfl]; ring
    push_cast; exact m2 _ _ e
  obtain ⟨P, hP⟩ := hbd
  set Q := b - P with hQ
  have hsum : P ^ 2 + Q ^ 2 = (a : ℤ) ^ 2 := by
    have hd' : d = 2 * P - b := by linarith
    rw [hQ]; subst hd'; nlinarith [hb, hd]
  have hprod : P * Q = 2 * (n : ℤ) * c₁ ^ 2 := by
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
    have hbq : (ℓ : ℤ) ∣ b := by
      have : b = P + Q := by rw [hQ]; ring
      rw [this]; exact dvd_add hP' hQ'
    have h9 : (ℓ : ℤ) * ℓ ∣ (n : ℤ) * (2 * c₁) ^ 2 := by
      have e : (n : ℤ) * (2 * c₁) ^ 2 = b ^ 2 - (a : ℤ) ^ 2 := by linarith
      rw [e]
      obtain ⟨u, hu⟩ := hbq
      obtain ⟨v, hv⟩ := hqa
      exact ⟨u ^ 2 - v ^ 2, by rw [hu, hv]; ring⟩
    by_cases hdc : (ℓ : ℤ) ∣ 2 * c₁
    · exact not_prime_dvd_both hg hℓ1 hqa hdc
    · have hpZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
      have hco : IsCoprime (ℓ : ℤ) (2 * c₁) :=
        (Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hdc
      have hco2 : IsCoprime ((ℓ : ℤ) * ℓ) ((2 * c₁) ^ 2) :=
        (hco.pow_right).mul_left (hco.pow_right)
      have h10 : (ℓ : ℤ) * ℓ ∣ (n : ℤ) := hco2.dvd_of_dvd_mul_right h9
      have h11 : ℓ * ℓ ∣ n := by exact_mod_cast h10
      have := hsf ℓ h11
      rw [Nat.isUnit_iff] at this
      exact hℓ.one_lt.ne' this
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAnyG step hn hc₁ hPQ hsum hprod
  exact IH a' hlt c' b' d' hc' hb' hd'

end oddframework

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

section generic_tail
variable {n : ℕ}
  (desc : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
      (a : ℤ) ^ 2 + n * c ^ 2 = b ^ 2 → (a : ℤ) ^ 2 - n * c ^ 2 = d ^ 2 → False)
include desc

lemma no_rat_of {U V W : ℚ} (hV : U ^ 2 + n = V ^ 2) (hW : U ^ 2 - n = W ^ 2) : False := by
  have hU0 : (U.den : ℤ) ≠ 0 := by exact_mod_cast U.den_ne_zero
  have hV0 : (V.den : ℤ) ≠ 0 := by exact_mod_cast V.den_ne_zero
  have hW0 : (W.den : ℤ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  apply desc (U.num * V.den * W.den).natAbs (U.den * V.den * W.den)
    (V.num * U.den * W.den) (W.num * U.den * V.den) (mul_ne_zero (mul_ne_zero hU0 hV0) hW0)
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 + n * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((V.num * U.den * W.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num V]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hV
    exact_mod_cast key
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 - n * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((W.num * U.den * V.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num W]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hW
    exact_mod_cast key

lemma y_eq_zero_cong_of {x y : ℚ} (h : (cong n).Equation x y) : y = 0 := by
  rw [equation_cong] at h
  by_contra hy
  apply no_rat_of desc (U := (x ^ 2 + (n : ℚ) ^ 2) / (2 * y))
    (V := (x ^ 2 + 2 * (n : ℚ) * x - (n : ℚ) ^ 2) / (2 * y))
    (W := (x ^ 2 - 2 * (n : ℚ) * x - (n : ℚ) ^ 2) / (2 * y))
  · field_simp
    linear_combination (4 * (n : ℚ)) * h
  · field_simp
    linear_combination (-4 * (n : ℚ)) * h

lemma y_eq_zero_cong_sq_of {k x y : ℚ} (hk : k ≠ 0) (h : (cong (n * k ^ 2)).Equation x y) :
    y = 0 := by
  have := y_eq_zero_cong_of desc (by
    have h' := cong_scale hk h
    have : ((n : ℚ) * k ^ 2) / k ^ 2 = n := by field_simp
    rwa [this] at h')
  exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hk)

theorem rank_cong_sq_of {k : ℚ} (hk : k ≠ 0) : Module.finrank ℤ (cong (n * k ^ 2)).Point = 0 :=
  have := finite_cong_of (fun _ _ h => y_eq_zero_cong_sq_of desc hk h)
  finrank_eq_zero_of_finite _

theorem not_congruentNumber_sq_of (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ¬ CongruentNumber.congruentNumber (n * k ^ 2) := by
  intro h
  have hn0 : n * k ^ 2 ≠ 0 := Nat.mul_ne_zero hn (pow_ne_zero 2 hk)
  obtain ⟨x, y, hxy, hy⟩ := point_of_congruent hn0 h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  exact hy (y_eq_zero_cong_sq_of desc hk' (by push_cast at hxy; exact hxy))

end generic_tail


section family
variable {t : ℕ} [ht : Fact t.Prime]

lemma ne_of_leg {x y : ℕ} [Fact x.Prime] (h : legendreSym x y ≠ 0) : y ≠ x := by
  rintro rfl; exact h ((legendreSym.eq_zero_iff _ _).mpr (by simp))

lemma qr_eq {x y : ℕ} [Fact x.Prime] [Fact y.Prime] (hx : x % 4 = 1) (hy : y ≠ 2) :
    legendreSym y x = legendreSym x y :=
  legendreSym.quadratic_reciprocity_one_mod_four hx hy

lemma qr_neg {x y : ℕ} [Fact x.Prime] [Fact y.Prime] (hx : x % 4 = 3) (hy : y % 4 = 3) :
    legendreSym y x = -legendreSym x y :=
  legendreSym.quadratic_reciprocity_three_mod_four hx hy

lemma natCast_eight_p (h8 : p % 8 = 3) : (p : ZMod 8) = 3 := by
  rw [← ZMod.natCast_mod p 8, h8]; rfl

lemma natCast_eight_q (h8 : q % 8 = 3) : (q : ZMod 8) = 3 := by
  rw [← ZMod.natCast_mod q 8, h8]; rfl

lemma natCast_eight_t (h8 : t % 8 = 3) : (t : ZMod 8) = 3 := by
  rw [← ZMod.natCast_mod t 8, h8]; rfl

lemma zmod16_pqt (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) :
    ((((p * q * t : ℕ) : ℤ) : ZMod 16) = 3 ∨ (((p * q * t : ℕ) : ℤ) : ZMod 16) = 11) := by
  have hp16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  have hq16 : q % 16 = 3 ∨ q % 16 = 11 := by omega
  have ht16 : t % 16 = 3 ∨ t % 16 = 11 := by omega
  have e : (((p * q * t : ℕ) : ℤ) : ZMod 16) =
      ((p % 16 : ℕ) : ZMod 16) * ((q % 16 : ℕ) : ZMod 16) * ((t % 16 : ℕ) : ZMod 16) := by
    push_cast; simp only [ZMod.natCast_mod]
  rw [e]
  rcases hp16 with h1 | h1 <;> rcases hq16 with h2 | h2 <;> rcases ht16 with h3 | h3 <;>
    rw [h1, h2, h3] <;> decide

lemma squarefree_pqt (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) : Squarefree (p * q * t) := by
  refine Nat.squarefree_mul_iff.mpr ⟨?_, Nat.squarefree_mul_iff.mpr ⟨?_, hp.out.prime.squarefree,
    hq.out.prime.squarefree⟩, ht.out.prime.squarefree⟩
  · exact Nat.Coprime.mul ((Nat.coprime_primes hp.out ht.out).mpr hpt)
      ((Nat.coprime_primes hq.out ht.out).mpr hqt)
  · exact (Nat.coprime_primes hp.out hq.out).mpr hpq

lemma splitpqt {X Y c : ℤ} (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) (h : IsCoprime X Y)
    (heq : X * Y = (p : ℤ) * q * t * c ^ 2) (hX : 0 < X) (hY : 0 < Y) :
    (∃ α γ, X = (p : ℤ) * α ^ 2 ∧ Y = (q : ℤ) * t * γ ^ 2) ∨
    (∃ α γ, X = (p : ℤ) * q * t * α ^ 2 ∧ Y = γ ^ 2) ∨
    (∃ α γ, X = (p : ℤ) * q * α ^ 2 ∧ Y = (t : ℤ) * γ ^ 2) ∨
    (∃ α γ, X = (p : ℤ) * t * α ^ 2 ∧ Y = (q : ℤ) * γ ^ 2) ∨
    (∃ α γ, X = α ^ 2 ∧ Y = (p : ℤ) * q * t * γ ^ 2) ∨
    (∃ α γ, X = (q : ℤ) * t * α ^ 2 ∧ Y = (p : ℤ) * γ ^ 2) ∨
    (∃ α γ, X = (q : ℤ) * α ^ 2 ∧ Y = (p : ℤ) * t * γ ^ 2) ∨
    (∃ α γ, X = (t : ℤ) * α ^ 2 ∧ Y = (p : ℤ) * q * γ ^ 2) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have h3 : (p : ℤ) ∣ X * Y := ⟨(q : ℤ) * t * c ^ 2, by rw [heq]; ring⟩
  rcases Int.Prime.dvd_mul' hp.out h3 with ⟨X', rfl⟩ | ⟨Y', rfl⟩
  · have hc : IsCoprime X' Y := h.of_mul_left_right
    have e : X' * Y = (q : ℤ) * t * c ^ 2 := by
      apply mul_left_cancel₀ hp0.ne'
      linear_combination heq
    have hX' : 0 < X' := pos_of_mul_pos_right hX hp0.le
    rcases splitpq (p := q) (q := t) hqt hc e hX' hY with
      ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩
    · exact Or.inl ⟨α, γ, by rw [hα], hγ⟩
    · exact Or.inr <| Or.inl ⟨α, γ, by rw [hα]; ring, hγ⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨α, γ, by rw [hα]; ring, hγ⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨α, γ, by rw [hα]; ring, hγ⟩
  · have hc : IsCoprime X Y' := h.of_mul_right_right
    have e : X * Y' = (q : ℤ) * t * c ^ 2 := by
      apply mul_left_cancel₀ hp0.ne'
      linear_combination heq
    have hY' : 0 < Y' := pos_of_mul_pos_right hY hp0.le
    rcases splitpq (p := q) (q := t) hqt hc e hX hY' with
      ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩ | ⟨α, γ, hα, hγ⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨α, γ, hα, by rw [hγ]; ring⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨α, γ, hα, by rw [hγ]⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨α, γ, hα, by rw [hγ]; ring⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨α, γ, hα, by rw [hγ]; ring⟩

set_option maxHeartbeats 16000000 in
/-- Descent step for `n = pqt`. -/
lemma stepPQT (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1)
    {a : ℕ} {P Q c₁ : ℤ} (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * p * q * t * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + p * q * t * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * q * t * c' ^ 2 = d' ^ 2 := by
  have hpq : p ≠ q := ne_of_leg (x := q) (y := p) (by rw [hL1]; norm_num)
  have hpt : p ≠ t := ne_of_leg (x := t) (y := p) (by rw [hL2]; norm_num)
  have hqt : q ≠ t := ne_of_leg (x := t) (y := q) (by rw [hL3]; norm_num)
  have hL_p_q : legendreSym p q = 1 := by have h := qr_neg (x := q) (y := p) (by omega) (by omega); linarith [h, hL1]
  have hL_p_t : legendreSym p t = 1 := by have h := qr_neg (x := t) (y := p) (by omega) (by omega); linarith [h, hL2]
  have hL_q_p : legendreSym q p = -1 := hL1
  have hL_q_t : legendreSym q t = 1 := by have h := qr_neg (x := t) (y := q) (by omega) (by omega); linarith [h, hL3]
  have hL_t_p : legendreSym t p = -1 := hL2
  have hL_t_q : legendreSym t q = -1 := hL3
  have hP8 : (p : ZMod 8) = 3 := natCast_eight_p hp8
  have hQ8 : (q : ZMod 8) = 3 := natCast_eight_q hq8
  have hT8 : (t : ZMod 8) = 3 := natCast_eight_t ht8
  have ha0 : (0 : ℤ) < a := by
    have : (0 : ℤ) < (a : ℤ) ^ 2 := by rw [← ha]; positivity
    rcases (Nat.cast_nonneg a : (0:ℤ) ≤ a).lt_or_eq with h | h
    · exact h
    · rw [← h] at this; simp at this
  have ht' : PythagoreanTriple P Q a := by unfold PythagoreanTriple; linear_combination ha
  obtain ⟨r, s, h1, h2, h3, h4, hpar, h6⟩ := ht'.coprime_classification' hPQ hPodd ha0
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
  have hfac : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
  have hkey : (r * s) * (r ^ 2 - s ^ 2) = (p : ℤ) * q * t * c₁ ^ 2 := by
    rw [h1, h2] at hprod; linarith
  have hX : IsCoprime (r * s) (r ^ 2 - s ^ 2) := (coprime_diff_sq_mul hcop).symm
  have hPpos : 0 < r ^ 2 - s ^ 2 := by rw [hfac]; positivity
  rcases hpar with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩
  · exfalso
    rcases splitpqt hpq hpt hqt hX hkey hrs hPpos with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · rw [hfac] at hf
      rcases splitp (p := p) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := q) (q := t) hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((q:ℤ) * t)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((q:ℤ) * t)) (D := 1) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := (t:ℤ)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := (q:ℤ)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitpq (p := q) (q := t) hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((q:ℤ) * t)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((q:ℤ) * t)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := (t:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := (q:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hfac] at hf
      rcases splitpqt hpq hpt hqt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := ((q:ℤ) * t))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := (t:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := (q:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := ((p:ℤ) * q * t))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := (p:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := ((p:ℤ) * t))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := 1) (B := ((p:ℤ) * q))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hfac] at hf
      rcases splitpq (p := p) (q := q) hpq hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (t:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := 1) (B := ((p:ℤ) * q))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (t:ℤ)) (K := ((p:ℤ) * q)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (t:ℤ)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (t:ℤ)) (Y := 1) (K := (p:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (t:ℤ)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (t:ℤ)) (Y := 1) (K := (q:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
    · rw [hfac] at hf
      rcases splitpq (p := p) (q := t) hpt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (q:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := 1) (B := ((p:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (q:ℤ)) (K := ((p:ℤ) * t)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (q:ℤ)) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (q:ℤ)) (Y := 1) (K := (p:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (q:ℤ)) (B := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (q:ℤ)) (Y := 1) (K := (t:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
    · rw [hfac] at hf
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop he hr hs
      rcases splitpqt hpq hpt hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := ((q:ℤ) * t)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * q * t)) (D := 1) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := ((p:ℤ) * q)) (Y := (t:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
          (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := ((p:ℤ) * t)) (Y := (q:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
          (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := ((p:ℤ) * q * t)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
          (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := ((q:ℤ) * t)) (Y := (p:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
          (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := ((p:ℤ) * t)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := ((p:ℤ) * q)) (B := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hfac] at hf
      rcases splitpq (p := q) (q := t) hqt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (p:ℤ)) (K := 1) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := 1) (B := ((q:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := (p:ℤ)) (K := ((q:ℤ) * t)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (p:ℤ)) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (p:ℤ)) (Y := 1) (K := (q:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := (p:ℤ)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := (p:ℤ)) (Y := 1) (K := (t:ℤ)) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) (by push_cast; (try simp only [hP8, hQ8, hT8]); decide)
            (by omega) (by omega) hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα]) (by ring)
    · rw [hfac] at hf
      rcases splitp (p := q) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := p) (q := t) hpt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((p:ℤ) * t)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * t)) (D := 1) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := (t:ℤ)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := (p:ℤ)) (B := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitpq (p := p) (q := t) hpt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((p:ℤ) * t)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * t)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := (t:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (t:ℤ)) (D := (p:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
    · rw [hfac] at hf
      rcases splitp (p := t) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := p) (q := q) hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((p:ℤ) * q)) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * q)) (D := 1) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := (q:ℤ)) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := (p:ℤ)) (B := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
      · rcases splitpq (p := p) (q := q) hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := 1) (D := ((p:ℤ) * q)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := ((p:ℤ) * q)) (D := 1) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (p:ℤ)) (D := (q:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
        · exact kill8 (r := r) (s := s) (γ := γ) (δ := δ) (β := β) (C := (q:ℤ)) (D := (p:ℤ)) (B := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hs2 hr2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hβ])
  · rcases splitpqt hpq hpt hqt hX hkey hrs hPpos with ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩ | ⟨e, f, he, hf⟩
    · rw [hfac] at hf
      rcases splitp (p := p) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := q) (q := t) hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact killZ (ℓ := q) (X := 1) (Y := ((-1) * (2 * (p:ℤ)))) (u := γ) (v := β)
            (W := (1 * ((t:ℤ) * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hq.out (by omega) hcop (x := (r + s)) (y := s)
              ⟨((t:ℤ) * δ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(p:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (-2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hq8, leg_neg_one (ℓ := q) (by omega), legendreSym.at_one, hL_q_p, hL_q_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := q) (X := 1) (Y := (p:ℤ)) (u := α) (v := β)
            (W := (1 * ((t:ℤ) * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hq.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨((t:ℤ) * γ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(p:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hq8, leg_neg_one (ℓ := q) (by omega), legendreSym.at_one, hL_q_p, hL_q_t] <;> norm_num)
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := (t:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := (q:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitpq (p := q) (q := t) hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := ((q:ℤ) * t)) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((q:ℤ) * t)) (D := 1) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact killZ (ℓ := p) (X := (q:ℤ)) (Y := ((-1) * 1)) (u := γ) (v := β)
            (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := p) (X := (t:ℤ)) (Y := ((-1) * 1)) (u := γ) (v := β)
            (W := (1 * (1 * α ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
              ⟨(1 * α ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (0) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
    · rw [hfac] at hf
      rcases splitpqt hpq hpt hqt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := 1) (A := (p:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := 1) (A := ((p:ℤ) * q * t))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (t:ℤ))) (u := γ) (v := β)
          (W := (1 * ((q:ℤ) * α ^ 2))) (by linarith [hα, hβ, hγ, hδ])
          (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
            ⟨((q:ℤ) * α ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
            ((dvd_pow h two_ne_zero).trans ⟨(t:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
            (2) (0) (0) (2) (by ring) (by ring))
          (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (q:ℤ))) (u := γ) (v := β)
          (W := (1 * ((t:ℤ) * α ^ 2))) (by linarith [hα, hβ, hγ, hδ])
          (fun h => no_two hp.out (by omega) hcop (x := r) (y := s)
            ⟨((t:ℤ) * α ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
            ((dvd_pow h two_ne_zero).trans ⟨(q:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
            (2) (0) (0) (2) (by ring) (by ring))
          (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        refine ⟨α.natAbs, β, δ, γ, ?_, ?_, ?_, ?_⟩
        · have h0' : r ≤ r ^ 2 := Int.le_self_sq r
          have hs2' : 0 < s ^ 2 := by positivity
          have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
          have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
          have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
          exact_mod_cast this
        · rintro rfl; simp at hβ; omega
        · rw [Int.natAbs_sq]; linarith [hα, hβ, hδ]
        · rw [Int.natAbs_sq]; linarith [hα, hβ, hγ]
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact killZ (ℓ := q) (X := 1) (Y := (p:ℤ)) (u := δ) (v := β)
          (W := (1 * ((t:ℤ) * α ^ 2))) (by linarith [hα, hβ, hγ, hδ])
          (fun h => no_two hq.out (by omega) hcop (x := r) (y := s)
            ⟨((t:ℤ) * α ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
            ((dvd_pow h two_ne_zero).trans ⟨(p:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
            (2) (0) (0) (2) (by ring) (by ring))
          (by simp only [legendreSym.mul, leg_two_three hq8, leg_neg_one (ℓ := q) (by omega), legendreSym.at_one, hL_q_p, hL_q_t] <;> norm_num)
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := 1) (A := (q:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · obtain ⟨γ, δ, hγ, hδ⟩ := split1 hsa hf hrms hsum_pos
        exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := 1) (A := (t:ℤ))
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
    · rw [hfac] at hf
      rcases splitpq (p := p) (q := q) hpq hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (t:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := 1) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (t:ℤ)) (A := ((p:ℤ) * q))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := 1) (A := ((p:ℤ) * q))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (t:ℤ)) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := 1) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := t) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (t:ℤ)) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := 1) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
    · rw [hfac] at hf
      rcases splitpq (p := p) (q := t) hpt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (q:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := 1) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (q:ℤ)) (A := ((p:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := 1) (A := ((p:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (q:ℤ)) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := 1) (A := (p:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := q) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (q:ℤ)) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := 1) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
    · rw [hfac] at hf
      obtain ⟨α, β, hα, hβ⟩ := split1 hcop he hr hs
      rcases splitpqt hpq hpt hqt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := ((q:ℤ) * t)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((p:ℤ) * q * t)) (D := 1) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((p:ℤ) * q)) (D := (t:ℤ)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((p:ℤ) * t)) (D := (q:ℤ)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := ((p:ℤ) * q * t)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((q:ℤ) * t)) (D := (p:ℤ)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := ((p:ℤ) * t)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · exfalso
        exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := ((p:ℤ) * q)) (A := 1)
          (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
    · rw [hfac] at hf
      rcases splitpq (p := q) (q := t) hqt hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (p:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := 1) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (p:ℤ)) (A := ((q:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := 1) (A := ((q:ℤ) * t))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (p:ℤ)) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := 1) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitp (p := p) hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := (p:ℤ)) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := 1) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
    · rw [hfac] at hf
      rcases splitp (p := q) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := p) (q := t) hpt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (q:ℤ))) (u := α) (v := β)
            (W := (1 * ((t:ℤ) * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
              ⟨((t:ℤ) * δ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(q:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (-2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := p) (X := 1) (Y := (2 * (q:ℤ))) (u := δ) (v := β)
            (W := (1 * ((t:ℤ) * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨((t:ℤ) * γ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(q:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := (t:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (t:ℤ)) (D := (p:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitpq (p := p) (q := t) hpt hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := ((p:ℤ) * t)) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((p:ℤ) * t)) (D := 1) (A := (q:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact killZ (ℓ := p) (X := (t:ℤ)) (Y := (2 * 1)) (u := δ) (v := β)
            (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := p) (X := (q:ℤ)) (Y := ((-1) * 1)) (u := α) (v := β)
            (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
              ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (-2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
    · rw [hfac] at hf
      rcases splitp (p := t) hcop he hr hs with ⟨α, β, hα, hβ⟩ | ⟨α, β, hα, hβ⟩
      · rcases splitpq (p := p) (q := q) hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact killZ (ℓ := p) (X := 1) (Y := ((-1) * (t:ℤ))) (u := α) (v := β)
            (W := (1 * ((q:ℤ) * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
              ⟨((q:ℤ) * δ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(t:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (-2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := p) (X := 1) (Y := (2 * (t:ℤ))) (u := δ) (v := β)
            (W := (1 * ((q:ℤ) * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨((q:ℤ) * γ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨(t:ℤ), by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (p:ℤ)) (D := (q:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := (q:ℤ)) (D := (p:ℤ)) (A := 1)
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
      · rcases splitpq (p := p) (q := q) hpq hsa hf hrms hsum_pos with ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩ | ⟨γ, δ, hγ, hδ⟩
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := 1) (D := ((p:ℤ) * q)) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact kill8s (r := r) (s := s) (γ := γ) (δ := δ) (α := α) (C := ((p:ℤ) * q)) (D := 1) (A := (t:ℤ))
            (by push_cast; (try simp only [hP8, hQ8, hT8]); decide) hr2 hs2 (by linarith [hγ]) (by linarith [hδ]) (by linarith [hα])
        · exfalso
          exact killZ (ℓ := p) (X := (q:ℤ)) (Y := (2 * 1)) (u := δ) (v := β)
            (W := (1 * (1 * γ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r - s)) (y := s)
              ⟨(1 * γ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)
        · exfalso
          exact killZ (ℓ := p) (X := (t:ℤ)) (Y := ((-1) * 1)) (u := α) (v := β)
            (W := (1 * (1 * δ ^ 2))) (by linarith [hα, hβ, hγ, hδ])
            (fun h => no_two hp.out (by omega) hcop (x := (r + s)) (y := s)
              ⟨(1 * δ ^ 2), by linarith [hα, hβ, hγ, hδ]⟩
              ((dvd_pow h two_ne_zero).trans ⟨1, by linarith [hα, hβ, hγ, hδ]⟩)
              (2) (-2) (0) (2) (by ring) (by ring))
            (by simp only [legendreSym.mul, leg_two_three hp8, leg_neg_one (ℓ := p) (by omega), legendreSym.at_one, hL_p_q, hL_p_t] <;> norm_num)

theorem iskra_three_descent (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1) :
    ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
      (a : ℤ) ^ 2 + p * q * t * c ^ 2 = b ^ 2 → (a : ℤ) ^ 2 - p * q * t * c ^ 2 = d ^ 2 → False := by
  have hpq : p ≠ q := ne_of_leg (x := q) (y := p) (by rw [hL1]; norm_num)
  have hpt : p ≠ t := ne_of_leg (x := t) (y := p) (by rw [hL2]; norm_num)
  have hqt : q ≠ t := ne_of_leg (x := t) (y := q) (by rw [hL3]; norm_num)
  intro a c b d hc hb hd
  exact odd_descent (n := p * q * t) (zmod16_pqt hp8 hq8 ht8) (squarefree_pqt hpq hpt hqt)
    (fun hP hQ hPodd hPQ ha hprod => by
      push_cast at hprod ⊢
      exact stepPQT hp8 hq8 ht8 hL1 hL2 hL3 hP hQ hPodd hPQ ha (by linarith))
    a c b d hc (by push_cast; exact hb) (by push_cast; exact hd)

/-- **Rank 0 for `n = pqt k²`**. -/
theorem rank_cong_iskra_three_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1) {k : ℚ} (hk : k ≠ 0) :
    Module.finrank ℤ (cong (p * q * t * k ^ 2)).Point = 0 := by
  have := rank_cong_sq_of (n := p * q * t) (fun a c b d hc hb hd =>
    iskra_three_descent hp8 hq8 ht8 hL1 hL2 hL3 a c b d hc (by push_cast at hb; exact hb) (by push_cast at hd; exact hd)) hk
  rw [show ((p : ℚ) * q * t * k ^ 2) = ((p * q * t : ℕ) : ℚ) * k ^ 2 by push_cast; ring]
  exact this

theorem rank_cong_iskra_three (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1) :
    Module.finrank ℤ (cong (p * q * t)).Point = 0 := by
  have h := rank_cong_iskra_three_sq hp8 hq8 ht8 hL1 hL2 hL3 (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

/-- **`pqt k²` is not a congruent number**. -/
theorem not_congruentNumber_iskra_three_sq (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1) {k : ℕ} (hk : k ≠ 0) :
    ¬ CongruentNumber.congruentNumber (p * q * t * k ^ 2) :=
  not_congruentNumber_sq_of (n := p * q * t) (fun a c b d hc hb hd =>
    iskra_three_descent hp8 hq8 ht8 hL1 hL2 hL3 a c b d hc (by push_cast at hb; exact hb) (by push_cast at hd; exact hd))
    (Nat.mul_ne_zero (Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero) ht.out.ne_zero) hk

theorem not_congruentNumber_iskra_three (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (ht8 : t % 8 = 3) (hL1 : legendreSym q p = -1) (hL2 : legendreSym t p = -1) (hL3 : legendreSym t q = -1) :
    ¬ CongruentNumber.congruentNumber (p * q * t) := by
  have h := not_congruentNumber_iskra_three_sq hp8 hq8 ht8 hL1 hL2 hL3 (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

end family

end CongruentNumberIskraThree

#print axioms CongruentNumberIskraThree.iskra_three_descent
#print axioms CongruentNumberIskraThree.rank_cong_iskra_three
#print axioms CongruentNumberIskraThree.rank_cong_iskra_three_sq
#print axioms CongruentNumberIskraThree.not_congruentNumber_iskra_three
#print axioms CongruentNumberIskraThree.not_congruentNumber_iskra_three_sq
