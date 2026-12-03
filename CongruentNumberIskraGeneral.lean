import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

/-! # Iskra's theorem

If `p₁, …, p_k` are distinct primes, all `≡ 3 (mod 8)`, with `(pᵢ/pⱼ) = -1` for `i < j`, then
`p₁ ⋯ p_k` is not a congruent number (B. Iskra, 1996).  The case of the empty list is Fermat's
`n = 1`, and `k = 1, 2` are Genocchi's cases.

Fermat-style 2-descent. If `a² ± n c²` are both squares with `c ≠ 0`, `gcd(a,c) = 1`, then `a` is
odd, `4 ∣ c`, and `PQ = 2n c₁²` for a primitive Pythagorean triple `P² + Q² = a²`.  With
`P = r² - s²`, `Q = 2rs`, the pairwise coprime `r = Aα²`, `s = Bβ²`, `r-s = Cγ²`, `r+s = Dδ²`
split the primes of `n`.  If every prime lies in `B`, either `r` is even (impossible mod 8) or
`r = α²`, `s = nβ²` is a smaller solution.  Otherwise let `ℓ` be the first prime (in the list
order) not in `B`: every prime of `A, C, D` other than `ℓ` comes after `ℓ`, so it is a square
mod `ℓ`, and one of two linear relations among the four squares is impossible mod `ℓ`. -/

namespace CongruentNumberIskraGeneral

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
theorem m16 : ∀ Pm A C : ZMod 16, (Pm = 1 ∨ Pm = 3 ∨ Pm = 9 ∨ Pm = 11) →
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

/-! ## Generic descent for odd squarefree `n ≡ 1, 3 (mod 8)` -/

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

/-- Fermat descent for a squarefree `n ≡ 1, 3 (mod 8)`, given the Pythagorean descent step. -/
theorem odd_descent {n : ℕ} (hn16 : ((n : ℤ) : ZMod 16) = 1 ∨ ((n : ℤ) : ZMod 16) = 3 ∨ ((n : ℤ) : ZMod 16) = 9 ∨
      ((n : ℤ) : ZMod 16) = 11)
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



/-! ## Iskra's theorem -/

section iskra

lemma split_list (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (hnd : l.Nodup) :
    ∀ {X Y c : ℤ}, IsCoprime X Y → X * Y = ((l.prod : ℕ) : ℤ) * c ^ 2 → 0 < X → 0 < Y →
      ∃ σ : ℕ → Bool, ∃ α γ : ℤ, X = (((l.filter σ).prod : ℕ) : ℤ) * α ^ 2 ∧
        Y = (((l.filter (fun x => !σ x)).prod : ℕ) : ℤ) * γ ^ 2 := by
  induction l with
  | nil =>
    intro X Y c h heq hX hY
    obtain ⟨α, γ, hα, hγ⟩ := split1 h (by simpa using heq) hX hY
    exact ⟨fun _ => true, α, γ, by simp [hα], by simp [hγ]⟩
  | cons p t ih =>
    intro X Y c h heq hX hY
    have hp : p.Prime := hl p (by simp)
    have hpt : p ∉ t := (List.nodup_cons.mp hnd).1
    have hl' : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    have hnd' := (List.nodup_cons.mp hnd).2
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hprod : (((p :: t).prod : ℕ) : ℤ) = p * ((t.prod : ℕ) : ℤ) := by
      rw [List.prod_cons, Nat.cast_mul]
    rw [hprod] at heq
    have h3 : (p : ℤ) ∣ X * Y := ⟨((t.prod : ℕ) : ℤ) * c ^ 2, by rw [heq]; ring⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h3 with ⟨X', rfl⟩ | ⟨Y', rfl⟩
    · have hc : IsCoprime X' Y := h.of_mul_left_right
      have e : X' * Y = ((t.prod : ℕ) : ℤ) * c ^ 2 := by
        apply mul_left_cancel₀ hp0.ne'
        linear_combination heq
      obtain ⟨σ, α, γ, hα, hγ⟩ := ih hl' hnd' hc e (pos_of_mul_pos_right hX hp0.le) hY
      refine ⟨fun x => if x = p then true else σ x, α, γ, ?_, ?_⟩
      · have hf : t.filter (fun x => if x = p then true else σ x) = t.filter σ :=
          List.filter_congr (fun x hx => by
            have : x ≠ p := fun h => hpt (h ▸ hx)
            simp [this])
        rw [List.filter_cons_of_pos (by simp), hf, List.prod_cons, Nat.cast_mul, hα]; ring
      · have hf : t.filter (fun x => !(if x = p then true else σ x)) = t.filter (fun x => !σ x) :=
          List.filter_congr (fun x hx => by
            have : x ≠ p := fun h => hpt (h ▸ hx)
            simp [this])
        rw [List.filter_cons_of_neg (by simp), hf, hγ]
    · have hc : IsCoprime X Y' := h.of_mul_right_right
      have e : X * Y' = ((t.prod : ℕ) : ℤ) * c ^ 2 := by
        apply mul_left_cancel₀ hp0.ne'
        linear_combination heq
      obtain ⟨σ, α, γ, hα, hγ⟩ := ih hl' hnd' hc e hX (pos_of_mul_pos_right hY hp0.le)
      refine ⟨fun x => if x = p then false else σ x, α, γ, ?_, ?_⟩
      · have hf : t.filter (fun x => if x = p then false else σ x) = t.filter σ :=
          List.filter_congr (fun x hx => by
            have : x ≠ p := fun h => hpt (h ▸ hx)
            simp [this])
        rw [List.filter_cons_of_neg (by simp), hf, hα]
      · have hf : t.filter (fun x => !(if x = p then false else σ x)) =
            t.filter (fun x => !σ x) :=
          List.filter_congr (fun x hx => by
            have : x ≠ p := fun h => hpt (h ▸ hx)
            simp [this])
        rw [List.filter_cons_of_pos (by simp), hf, List.prod_cons, Nat.cast_mul, hγ]; ring

lemma jac_prod (L : List ℕ) (b : ℕ) :
    jacobiSym (((L.prod : ℕ)) : ℤ) b = (L.map (fun x : ℕ => jacobiSym (x : ℤ) b)).prod := by
  induction L with
  | nil => simp [jacobiSym.one_left]
  | cons x L ih => rw [List.prod_cons, Nat.cast_mul, jacobiSym.mul_left, ih, List.map_cons,
      List.prod_cons]

lemma jac_one_of (L : List ℕ) (b : ℕ) (h : ∀ x ∈ L, jacobiSym (x : ℤ) b = 1) :
    jacobiSym (((L.prod : ℕ)) : ℤ) b = 1 := by
  rw [jac_prod]
  apply List.prod_eq_one
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact h x hx

lemma first_not (l : List ℕ) (p : ℕ → Bool) :
    (∀ x ∈ l, p x = true) ∨
      ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ (∀ y ∈ l₁, p y = true) ∧ p x = false := by
  induction l with
  | nil => left; simp
  | cons a t ih =>
    cases ha : p a with
    | false => right; exact ⟨[], a, t, by simp, by simp, ha⟩
    | true =>
      rcases ih with h | ⟨l₁, x, l₂, rfl, h1, hx⟩
      · left; intro y hy; simp at hy; rcases hy with rfl | hy; exact ha; exact h y hy
      · right; refine ⟨a :: l₁, x, l₂, by simp, ?_, hx⟩
        intro y hy; simp at hy; rcases hy with rfl | hy; exact ha; exact h1 y hy

lemma prod_mod8 (l : List ℕ) (h8 : ∀ p ∈ l, p % 8 = 3) : l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.prod_cons, Nat.mul_mod, h8 x (by simp)]
    rcases ih (fun p hp => h8 p (by simp [hp])) with h | h <;> rw [h] <;> norm_num

lemma sqf_prod (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (hnd : l.Nodup) : Squarefree l.prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hl p (by simp)
    rw [List.prod_cons]
    refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.prime.squarefree,
      ih (fun q hq => hl q (by simp [hq])) (List.nodup_cons.mp hnd).2⟩
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => ?_)
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_prod_iff).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hp (hl q (by simp [hq]))).mp hpq
    exact (List.nodup_cons.mp hnd).1 (this ▸ hq)

lemma leg_of_jac {ℓ : ℕ} [Fact ℓ.Prime] (a : ℤ) : legendreSym ℓ a = jacobiSym a ℓ :=
  jacobiSym.legendreSym.to_jacobiSym ℓ a

/-- The leaf kill: `ℓ ≡ 3 (mod 8)` divides one of the coefficients `A, C, D` and the other two are
squares modulo `ℓ`. -/
lemma iskra_kill {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h8 : ℓ % 8 = 3) {r s α β γ δ : ℤ} {A B C D : ℕ}
    (hcop : IsCoprime r s) (hα : r = A * α ^ 2) (hβ : s = B * β ^ 2) (hγ : r - s = C * γ ^ 2)
    (hδ : r + s = D * δ ^ 2)
    (hslot : (ℓ ∣ A ∧ jacobiSym C ℓ = 1 ∧ jacobiSym D ℓ = 1) ∨
      (ℓ ∣ C ∧ jacobiSym A ℓ = 1 ∧ jacobiSym D ℓ = 1) ∨
      (ℓ ∣ D ∧ jacobiSym A ℓ = 1 ∧ jacobiSym C ℓ = 1)) : False := by
  have hℓ1 : (1 : ℤ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have key : (ℓ : ℤ) ∣ r → (ℓ : ℤ) ∣ s → False := fun h1 h2 => by
    have := hcop.isUnit_of_dvd' h1 h2; rw [Int.isUnit_iff] at this; omega
  have hm1 : legendreSym ℓ (-1) = -1 := leg_neg_one (by omega)
  have h2 : legendreSym ℓ 2 = -1 := leg_two_three h8
  -- in every case `ℓ ∣ r` would follow from `ℓ ∣ s`
  have hsr : (ℓ : ℤ) ∣ s → (ℓ : ℤ) ∣ r := by
    intro hs
    rcases hslot with ⟨hd, -, -⟩ | ⟨hd, -, -⟩ | ⟨hd, -, -⟩
    · rw [hα]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
    · have : (ℓ : ℤ) ∣ r - s := by rw [hγ]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
      have := dvd_add this hs; simpa using this
    · have : (ℓ : ℤ) ∣ r + s := by rw [hδ]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
      have := dvd_sub this hs; simpa using this
  have hsB : ¬ (ℓ : ℤ) ∣ (B : ℤ) := fun h => key (hsr (by rw [hβ]; exact dvd_mul_of_dvd_left h _))
    (by rw [hβ]; exact dvd_mul_of_dvd_left h _)
  have hsβ : ¬ (ℓ : ℤ) ∣ β := fun h => by
    have hs : (ℓ : ℤ) ∣ s := by rw [hβ]; exact dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) _
    exact key (hsr hs) hs
  have hB : legendreSym ℓ (B : ℤ) = 1 ∨ legendreSym ℓ (B : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one ℓ (fun h0 => hsB ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
  rcases hslot with ⟨⟨A', hA'⟩, hC, hD⟩ | ⟨⟨C', hC'⟩, hA, hD⟩ | ⟨⟨D', hD'⟩, hA, hC⟩
  · have hAz : (A : ℤ) = ℓ * A' := by exact_mod_cast hA'
    rw [← leg_of_jac] at hC hD
    rcases hB with hB | hB
    · exact killZ (ℓ := ℓ) (X := C) (Y := (-1) * B) (u := γ) (v := β) (W := A' * α ^ 2)
        (by linear_combination -hγ - hβ + hα + α ^ 2 * hAz) hsβ
        (by simp only [legendreSym.mul, hC, hB, hm1]; norm_num)
    · exact killZ (ℓ := ℓ) (X := D) (Y := B) (u := δ) (v := β) (W := A' * α ^ 2)
        (by linear_combination -hδ + hβ + hα + α ^ 2 * hAz) hsβ
        (by simp only [legendreSym.mul, hD, hB]; norm_num)
  · have hCz : (C : ℤ) = ℓ * C' := by exact_mod_cast hC'
    rw [← leg_of_jac] at hA hD
    rcases hB with hB | hB
    · exact killZ (ℓ := ℓ) (X := D) (Y := 2 * B) (u := δ) (v := β) (W := C' * γ ^ 2)
        (by linear_combination -hδ + 2 * hβ + hγ + γ ^ 2 * hCz) hsβ
        (by simp only [legendreSym.mul, hD, hB, h2]; norm_num)
    · exact killZ (ℓ := ℓ) (X := A) (Y := B) (u := α) (v := β) (W := C' * γ ^ 2)
        (by linear_combination -hα + hβ + hγ + γ ^ 2 * hCz) hsβ
        (by simp only [legendreSym.mul, hA, hB]; norm_num)
  · have hDz : (D : ℤ) = ℓ * D' := by exact_mod_cast hD'
    rw [← leg_of_jac] at hA hC
    rcases hB with hB | hB
    · exact killZ (ℓ := ℓ) (X := A) (Y := (-1) * B) (u := α) (v := β) (W := D' * δ ^ 2)
        (by linear_combination -hα - hβ + hδ + δ ^ 2 * hDz) hsβ
        (by simp only [legendreSym.mul, hA, hB, hm1]; norm_num)
    · exact killZ (ℓ := ℓ) (X := C) (Y := (-1) * (2 * B)) (u := γ) (v := β) (W := D' * δ ^ 2)
        (by linear_combination -hγ - 2 * hβ + hδ + δ ^ 2 * hDz) hsβ
        (by simp only [legendreSym.mul, hC, hB, hm1, h2]; norm_num)

variable (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (h8 : ∀ p ∈ l, p % 8 = 3)
  (hord : l.Pairwise (fun p q : ℕ => jacobiSym (p : ℤ) q = -1))

include hl hord in
lemma iskra_nodup : l.Nodup := by
  refine hord.imp_of_mem (fun {a b} ha hb hab heq => ?_)
  subst heq
  have hp := hl a ha
  haveI : NeZero a := ⟨hp.ne_zero⟩
  have : jacobiSym (a : ℤ) a = 0 := by
    rw [jacobiSym.eq_zero_iff_not_coprime]
    simp [Int.gcd_natCast_natCast, hp.one_lt.ne']
  rw [this] at hab; norm_num at hab

set_option maxHeartbeats 4000000 in
include hl h8 hord in
lemma iskra_step {a : ℕ} {P Q c₁ : ℤ} (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * ((l.prod : ℕ) : ℤ) * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧
      (a' : ℤ) ^ 2 + ((l.prod : ℕ) : ℤ) * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - ((l.prod : ℕ) : ℤ) * c' ^ 2 = d' ^ 2 := by
  have hnd := iskra_nodup l hl hord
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
  have hfac : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
  have hkey : (r * s) * (r ^ 2 - s ^ 2) = ((l.prod : ℕ) : ℤ) * c₁ ^ 2 := by
    rw [h1, h2] at hprod; linarith
  have hX : IsCoprime (r * s) (r ^ 2 - s ^ 2) := (coprime_diff_sq_mul hcop).symm
  have hPpos : 0 < r ^ 2 - s ^ 2 := by rw [hfac]; positivity
  obtain ⟨σ1, e, f, he, hf⟩ := split_list l hl hnd hX hkey hrs hPpos
  rw [hfac] at hf
  have hl1 : ∀ p ∈ l.filter σ1, p.Prime := fun p hp => hl p (List.mem_filter.mp hp).1
  have hl2 : ∀ p ∈ l.filter (fun x => !σ1 x), p.Prime := fun p hp => hl p (List.mem_filter.mp hp).1
  obtain ⟨σ2, α, β, hα, hβ⟩ := split_list _ hl1 (hnd.filter _) hcop he hr hs
  obtain ⟨σ3, γ, δ, hγ, hδ⟩ := split_list _ hl2 (hnd.filter _) hsa hf hrms hsum_pos
  rcases first_not l (fun x => σ1 x && !σ2 x) with hall | ⟨l₁, ℓ, l₂, hsplit, hl₁, hℓB⟩
  · -- every prime sits in `s`
    have hA : (l.filter σ1).filter σ2 = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have := hall x (List.mem_filter.mp hx).1; simp at this; simp [this.2]
    have hB : (l.filter σ1).filter (fun x => !σ2 x) = l := by
      rw [List.filter_filter, List.filter_eq_self]; intro x hx
      have := hall x hx; simpa [Bool.and_comm] using this
    have hC : (l.filter (fun x => !σ1 x)).filter σ3 = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have := hall x (List.mem_filter.mp hx).1; have h' := (List.mem_filter.mp hx).2
      simp at this h'; simp [this.1] at h'
    have hD : (l.filter (fun x => !σ1 x)).filter (fun x => !σ3 x) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have := hall x (List.mem_filter.mp hx).1; have h' := (List.mem_filter.mp hx).2
      simp at this h'; simp [this.1] at h'
    rw [hA] at hα; rw [hB] at hβ; rw [hC] at hγ; rw [hD] at hδ
    simp only [List.prod_nil, Nat.cast_one, one_mul] at hα hγ hδ
    rcases hpar with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩
    · exfalso
      exact kill8e (F := r - s) (G := r + s) (w := r) (u := γ) (v := δ) (x := α) (X := 1) (Y := 1)
        (K := 1) (by decide) (by decide) (by omega) (by omega) hr2 (by linarith [hγ])
        (by linarith [hδ]) (by linarith [hα]) (by ring)
    · refine ⟨α.natAbs, β, δ, γ, ?_, ?_, ?_, ?_⟩
      · have h0' : r ≤ r ^ 2 := Int.le_self_sq r
        have hs2' : 0 < s ^ 2 := by positivity
        have h0 : (α.natAbs : ℤ) ≤ (α.natAbs : ℤ) ^ 2 := Int.le_self_sq _
        have hu2 : ((α.natAbs : ℤ)) ^ 2 = r := by rw [Int.natAbs_sq]; exact hα.symm
        have : (α.natAbs : ℤ) < a := by rw [h3]; linarith
        exact_mod_cast this
      · rintro rfl; simp at hβ; omega
      · rw [Int.natAbs_sq]; linarith [hα, hβ, hδ]
      · rw [Int.natAbs_sq]; linarith [hα, hβ, hγ]
  · exfalso
    have hℓl : ℓ ∈ l := by rw [hsplit]; simp
    haveI : Fact ℓ.Prime := ⟨hl ℓ hℓl⟩
    have hℓ8 : ℓ % 8 = 3 := h8 ℓ hℓl
    have hpw := hord
    rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
    have hafter : ∀ x ∈ l₂, jacobiSym (x : ℤ) ℓ = 1 := by
      intro x hx
      have hx' : x ∈ l := by rw [hsplit]; simp [hx]
      have h1' : jacobiSym (ℓ : ℤ) x = -1 := hpw.2.1.1 x hx
      have hqr := jacobiSym.quadratic_reciprocity_three_mod_four (a := x) (b := ℓ)
        (by have := h8 x hx'; omega) (by omega)
      rw [hqr, h1']; norm_num
    -- a prime outside `s` and different from `ℓ` lies after `ℓ`
    have hloc : ∀ x ∈ l, (σ1 x && !σ2 x) = false → x ≠ ℓ → x ∈ l₂ := by
      intro x hx hxB hxℓ
      rw [hsplit] at hx; simp at hx
      rcases hx with hx | rfl | hx
      · rw [hl₁ x hx] at hxB; exact absurd hxB (by decide)
      · exact absurd rfl hxℓ
      · exact hx
    have jac_of : ∀ (pr : ℕ → Bool), pr ℓ = false → (∀ x, pr x = true → (σ1 x && !σ2 x) = false) →
        jacobiSym (((l.filter pr).prod : ℕ) : ℤ) ℓ = 1 := by
      intro pr hpr hB
      apply jac_one_of
      intro x hx
      obtain ⟨hxl, hxp⟩ := List.mem_filter.mp hx
      exact hafter x (hloc x hxl (hB x hxp) (fun h => by rw [h, hpr] at hxp; exact absurd hxp (by decide)))
    rw [List.filter_filter] at hα hβ hγ hδ
    apply iskra_kill (ℓ := ℓ) hℓ8 hcop hα hβ hγ hδ
    cases h1 : σ1 ℓ with
    | true =>
      have h2' : σ2 ℓ = true := by simpa [h1] using hℓB
      left
      refine ⟨List.dvd_prod (List.mem_filter.mpr ⟨hℓl, by simp [h1, h2']⟩), ?_, ?_⟩
      · exact jac_of _ (by simp [h1]) (fun x hx => by simp at hx; simp [hx.2])
      · exact jac_of _ (by simp [h1]) (fun x hx => by simp at hx; simp [hx.2])
    | false =>
      cases h3' : σ3 ℓ with
      | true =>
        right; left
        refine ⟨List.dvd_prod (List.mem_filter.mpr ⟨hℓl, by simp [h1, h3']⟩), ?_, ?_⟩
        · exact jac_of _ (by simp [h1]) (fun x hx => by simp at hx; simp [hx])
        · exact jac_of _ (by simp [h3']) (fun x hx => by simp at hx; simp [hx.2])
      | false =>
        right; right
        refine ⟨List.dvd_prod (List.mem_filter.mpr ⟨hℓl, by simp [h1, h3']⟩), ?_, ?_⟩
        · exact jac_of _ (by simp [h1]) (fun x hx => by simp at hx; simp [hx])
        · exact jac_of _ (by simp [h3']) (fun x hx => by simp at hx; simp [hx.2])

include hl h8 hord in
theorem iskra_descent : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
    (a : ℤ) ^ 2 + ((l.prod : ℕ) : ℤ) * c ^ 2 = b ^ 2 →
    (a : ℤ) ^ 2 - ((l.prod : ℕ) : ℤ) * c ^ 2 = d ^ 2 → False := by
  have hnd := iskra_nodup l hl hord
  have hn16 : (((l.prod : ℕ) : ℤ) : ZMod 16) = 1 ∨ (((l.prod : ℕ) : ℤ) : ZMod 16) = 3 ∨
      (((l.prod : ℕ) : ℤ) : ZMod 16) = 9 ∨ (((l.prod : ℕ) : ℤ) : ZMod 16) = 11 := by
    have h := prod_mod8 l h8
    have h16 : l.prod % 16 = 1 ∨ l.prod % 16 = 3 ∨ l.prod % 16 = 9 ∨ l.prod % 16 = 11 := by omega
    have e : (((l.prod : ℕ) : ℤ) : ZMod 16) = ((l.prod % 16 : ℕ) : ZMod 16) := by
      rw [Int.cast_natCast, ZMod.natCast_mod]
    rw [e]
    rcases h16 with h | h | h | h <;> rw [h] <;> decide
  exact odd_descent hn16 (sqf_prod l hl hnd) (fun hP hQ hPodd hPQ ha hprod =>
    iskra_step l hl h8 hord hP hQ hPodd hPQ ha hprod)

include hl h8 hord in
/-- **Iskra's theorem.** If `p₁, …, p_k` are distinct primes `≡ 3 (mod 8)` with
`(pᵢ/pⱼ) = -1` for `i < j`, then `p₁ ⋯ p_k · m²` is not a congruent number (`m ≠ 0`). -/
theorem not_congruentNumber_iskra_sq {m : ℕ} (hm : m ≠ 0) :
    ¬ CongruentNumber.congruentNumber (l.prod * m ^ 2) :=
  not_congruentNumber_sq_of (n := l.prod) (iskra_descent l hl h8 hord)
    (sqf_prod l hl (iskra_nodup l hl hord)).ne_zero hm

include hl h8 hord in
/-- **Iskra's theorem.** -/
theorem not_congruentNumber_iskra : ¬ CongruentNumber.congruentNumber l.prod := by
  have h := not_congruentNumber_iskra_sq l hl h8 hord one_ne_zero
  rwa [one_pow, mul_one] at h

include hl h8 hord in
theorem rank_cong_iskra : Module.finrank ℤ (cong (l.prod : ℚ)).Point = 0 := by
  have h := rank_cong_sq_of (n := l.prod) (iskra_descent l hl h8 hord) (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

end iskra

end CongruentNumberIskraGeneral

#print axioms CongruentNumberIskraGeneral.not_congruentNumber_iskra
#print axioms CongruentNumberIskraGeneral.not_congruentNumber_iskra_sq
#print axioms CongruentNumberIskraGeneral.rank_cong_iskra
