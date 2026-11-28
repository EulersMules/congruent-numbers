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
# 17 is not a congruent number

There is no right triangle with rational sides and area 17. Equivalently, the
elliptic curve `y² = x³ - 289x` has Mordell–Weil rank 0 over `ℚ`, and its
rational points are exactly `{O, (0,0), (17,0), (-17,0)}`. The same holds with
17 replaced by `17 k²` for any nonzero rational `k`.

The argument is a 2-descent in Fermat's style. After the first descent, three residual
branches remain. Each reduces to an equation `m⁴ + t m² n² + c² n⁴ = 17 g²` with `m, n` coprime;
quadratic reciprocity shows that `m` and `n` are squares modulo 17, which a
finite check modulo 17 rules out.

Formalised by the Euler's Mules team, Jonathan Stokes.

*References:*
- [Wikipedia (Congruent number)](https://en.wikipedia.org/wiki/Congruent_number)
- [Keith Conrad, *The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
-/

namespace CongruentNumberSeventeen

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
theorem m16 : ∀ Pm A C : ZMod 16, (Pm = 1) →
    (∃ B : ZMod 16, A ^ 2 + Pm * C ^ 2 = B ^ 2) →
    (∃ D : ZMod 16, A ^ 2 - Pm * C ^ 2 = D ^ 2) → ¬ (8 * A = 0 ∧ 8 * C = 0) →
    8 * A ≠ 0 ∧ 4 * C = 0 := by decide

section
variable {p : ℕ} [hp : Fact p.Prime]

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


end


lemma zcast_of_emod {x r : ℤ} {n : ℕ} (h : x % (n : ℤ) = r) : ((x : ℤ) : ZMod n) = (r : ZMod n) := by
  rw [← ZMod.intCast_mod x n, h]

/-- Jacobi step for an odd positive modulus. -/
lemma sq17_odd (o : ℕ) (ho : Odd o) (X Y : ℤ) (hX : IsCoprime (o : ℤ) X) (hY : IsCoprime (o : ℤ) Y)
    (hd : (o : ℤ) ∣ 17 * Y ^ 2 - X ^ 2) : IsSquare ((o : ℤ) : ZMod 17) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hgX : X.gcd (o : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hX.symm
  have hgY : Y.gcd (o : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hY.symm
  have hmod : (17 * Y ^ 2) % (o : ℤ) = X ^ 2 % (o : ℤ) := ((Int.modEq_iff_dvd).mpr hd).symm
  have h1 : jacobiSym 17 o = 1 := by
    have e : jacobiSym (17 * Y ^ 2) o = jacobiSym (X ^ 2) o := by
      rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left]
    rw [jacobiSym.mul_left, jacobiSym.sq_one' hgY, jacobiSym.sq_one' hgX, mul_one] at e
    exact e
  have h2 : jacobiSym (o : ℤ) 17 = 1 := by
    have := jacobiSym.quadratic_reciprocity_one_mod_four (a := 17) (b := o) (by norm_num) ho
    push_cast at this
    rw [← this]; exact h1
  by_cases h0 : ((o : ℤ) : ZMod 17) = 0
  · rw [h0]; exact ⟨0, by ring⟩
  · rw [← jacobiSym.legendreSym.to_jacobiSym] at h2
    exact (legendreSym.eq_one_iff 17 h0).mp h2

lemma sq17 (m X Y : ℤ) (hX : IsCoprime m X) (hY : IsCoprime m Y) (hd : m ∣ 17 * Y ^ 2 - X ^ 2) :
    IsSquare ((m : ℤ) : ZMod 17) := by
  by_cases hm : m = 0
  · rw [hm]; exact ⟨0, by simp⟩
  have hn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  obtain ⟨k, o, ho, hko⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hom : (o : ℤ) ∣ m := by
    have h1 : (o : ℤ) ∣ (m.natAbs : ℤ) := ⟨2 ^ k, by rw [hko]; push_cast; ring⟩
    exact h1.trans (Int.natAbs_dvd.mpr dvd_rfl)
  have hsq := sq17_odd o ho X Y (hX.of_isCoprime_of_dvd_left hom) (hY.of_isCoprime_of_dvd_left hom)
    (hom.trans hd)
  have h2 : IsSquare (2 : ZMod 17) := ⟨6, by decide⟩
  have hneg : IsSquare (-1 : ZMod 17) := ⟨4, by decide⟩
  have hpos : IsSquare (((m.natAbs : ℕ) : ℤ) : ZMod 17) := by
    rw [hko]; push_cast
    exact (h2.pow k).mul (by exact_mod_cast hsq)
  rcases Int.natAbs_eq m with h | h
  · rw [h]; exact hpos
  · rw [h]; push_cast
    rw [neg_eq_neg_one_mul]
    exact hneg.mul (by exact_mod_cast hpos)

/-- Core obstruction: `m⁴ + k m² n² + c² n⁴ = 17 g²` with the mod-17 check `hk`. -/
lemma noSol (k c : ℤ) (hk : ∀ x y : ZMod 17, x ^ 8 + (k : ZMod 17) * x ^ 4 * y ^ 4 + (c : ZMod 17) ^ 2 * y ^ 8 = 0 →
      x = 0 ∧ y = 0) {m n g : ℤ} (hmn : IsCoprime m n) (hmc : IsCoprime m c)
    (h : m ^ 4 + k * m ^ 2 * n ^ 2 + c ^ 2 * n ^ 4 = 17 * g ^ 2) : False := by
  have hmX : IsCoprime m (c * n ^ 2) := hmc.mul_right (hmn.pow_right)
  have hmg : IsCoprime m g := by
    have h1 : IsCoprime m ((c * n ^ 2) ^ 2 + m * (m ^ 3 + k * m * n ^ 2)) :=
      (hmX.pow_right (n := 2)).add_mul_left_right _
    rw [show (c * n ^ 2) ^ 2 + m * (m ^ 3 + k * m * n ^ 2) = 17 * g ^ 2 by linear_combination h] at h1
    exact (IsCoprime.pow_right_iff two_pos).mp h1.of_mul_right_right
  have hnm : IsCoprime n m := hmn.symm
  have hng : IsCoprime n g := by
    have h1 : IsCoprime n ((m ^ 2) ^ 2 + n * (k * m ^ 2 * n + c ^ 2 * n ^ 3)) :=
      ((hnm.pow_right (n := 2)).pow_right (n := 2)).add_mul_left_right _
    rw [show (m ^ 2) ^ 2 + n * (k * m ^ 2 * n + c ^ 2 * n ^ 3) = 17 * g ^ 2 by linear_combination h] at h1
    exact (IsCoprime.pow_right_iff two_pos).mp h1.of_mul_right_right
  obtain ⟨x, hx⟩ := sq17 m (c * n ^ 2) g hmX hmg ⟨m ^ 3 + k * m * n ^ 2, by linear_combination -h⟩
  obtain ⟨y, hy⟩ := sq17 n (m ^ 2) g (hnm.pow_right) hng
    ⟨k * m ^ 2 * n + c ^ 2 * n ^ 3, by linear_combination -h⟩
  have e := congrArg (fun z : ℤ => (z : ZMod 17)) h
  push_cast at e
  rw [hx, hy, show (17 : ZMod 17) = 0 by decide, zero_mul] at e
  obtain ⟨h0x, h0y⟩ := hk x y (by linear_combination e)
  have hm0 : ((m : ℤ) : ZMod 17) = 0 := by rw [hx, h0x]; ring
  have hn0 : ((n : ℤ) : ZMod 17) = 0 := by rw [hy, h0y]; ring
  have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 17).mp hm0
  have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 17).mp hn0
  have := hmn.isUnit_of_dvd' d1 d2
  rw [Int.isUnit_iff] at this; norm_num at this

theorem chk6 : ∀ x y : ZMod 17, x ^ 8 + ((6 : ℤ) : ZMod 17) * x ^ 4 * y ^ 4 + ((1 : ℤ) : ZMod 17) ^ 2 * y ^ 8 = 0 →
      x = 0 ∧ y = 0 := by decide
theorem chkm6 : ∀ x y : ZMod 17, x ^ 8 + ((-6 : ℤ) : ZMod 17) * x ^ 4 * y ^ 4 + ((1 : ℤ) : ZMod 17) ^ 2 * y ^ 8 = 0 →
      x = 0 ∧ y = 0 := by decide
theorem chk0 : ∀ x y : ZMod 17, x ^ 8 + ((0 : ℤ) : ZMod 17) * x ^ 4 * y ^ 4 + ((2 : ℤ) : ZMod 17) ^ 2 * y ^ 8 = 0 →
      x = 0 ∧ y = 0 := by decide



lemma mod4cases (x : ℤ) : (x % 2 = 0 ∧ ((x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2)) ∨
    (x % 2 = 1 ∧ ((x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3)) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h
  · left; exact ⟨by omega, Or.inl (by rw [zcast_of_emod (n := 4) h]; rfl)⟩
  · right; exact ⟨by omega, Or.inl (by rw [zcast_of_emod (n := 4) h]; rfl)⟩
  · left; exact ⟨by omega, Or.inr (by rw [zcast_of_emod (n := 4) h]; rfl)⟩
  · right; exact ⟨by omega, Or.inr (by rw [zcast_of_emod (n := 4) h]; rfl)⟩

lemma odd_of4 {x : ℤ} (h : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3) : x % 2 = 1 := by
  rcases mod4cases x with ⟨_, h2⟩ | ⟨h1, _⟩
  · exfalso; rcases h with h | h <;> rcases h2 with h2 | h2 <;> rw [h2] at h <;> exact absurd h (by decide)
  · exact h1

lemma even_of4 {x : ℤ} (h : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) : x % 2 = 0 := by
  rcases mod4cases x with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exfalso; rcases h with h | h <;> rcases h2 with h2 | h2 <;> rw [h2] at h <;> exact absurd h (by decide)

lemma oddsum4 {x : ℤ} (h : x % 2 = 1) : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  rcases mod4cases x with ⟨h1, _⟩ | ⟨_, h2⟩
  · omega
  · exact h2

theorem dec4a : ∀ A B : ZMod 4, ∀ E : ZMod 4, (A ^ 2 + B ^ 2 = 1 ∨ A ^ 2 + B ^ 2 = 3) →
    A ^ 2 - B ^ 2 = E ^ 2 → ((A = 1 ∨ A = 3) ∧ (B = 0 ∨ B = 2)) ∧ (E = 1 ∨ E = 3) := by decide

theorem dec4b : ∀ A B F : ZMod 4, (A ^ 2 + B ^ 2 = 1 ∨ A ^ 2 + B ^ 2 = 3) → (A ^ 2) ^ 2 - (B ^ 2) ^ 2 = F ^ 2 →
    (B = 0 ∨ B = 2) ∧ (F = 1 ∨ F = 3) := by decide

lemma coprime_of_sq_eq {x y z : ℤ} (h : IsCoprime z y) (e : z ^ 2 = x ^ 2 + y ^ 2) : IsCoprime x y := by
  have h1 : IsCoprime (x ^ 2 + y * y) y := by
    rw [show x ^ 2 + y * y = z ^ 2 by rw [e]; ring]; exact h.pow_left
  have h2 : IsCoprime (x ^ 2) y := IsCoprime.add_mul_left_left_iff.mp h1
  exact (IsCoprime.pow_left_iff two_pos).mp h2

/-- Branch `r + s = 17 γ²`: `α² - β² = δ²`, `α² + β² = 17 γ²`. -/
lemma caseIV {α β γ δ : ℤ} (hcop : IsCoprime α β) (hodd : (α ^ 2 + β ^ 2) % 2 = 1)
    (h1 : α ^ 2 - β ^ 2 = δ ^ 2) (h2 : α ^ 2 + β ^ 2 = 17 * γ ^ 2) : False := by
  have hs := oddsum4 hodd
  push_cast at hs
  have e1 := congrArg (fun z : ℤ => (z : ZMod 4)) h1
  push_cast at e1
  obtain ⟨⟨hA, hB⟩, hD⟩ := dec4a _ _ _ hs e1
  have hα0 : α ≠ 0 := by rintro rfl; have := odd_of4 hA; simp at this
  obtain ⟨m, n, hm1, hm2, hm3, hm4, -, -⟩ :=
    (show PythagoreanTriple δ β |α| by unfold PythagoreanTriple; linear_combination -h1 - sq_abs α)
      |>.coprime_classification'
      (Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_sq_eq hcop (by linarith)))
      (odd_of4 hD) (abs_pos.mpr hα0)
  have ha2 : α ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by rw [← sq_abs, hm3]
  exact noSol 6 1 chk6 (Int.isCoprime_iff_gcd_eq_one.mpr hm4) isCoprime_one_right
    (g := γ) (by rw [ha2, hm2] at h2; linear_combination h2)

/-- Branch `r - s = 17 δ²`: `α² - β² = 17 δ²`, `α² + β² = γ²`. -/
lemma caseIII {α β γ δ : ℤ} (hcop : IsCoprime α β) (hodd : (α ^ 2 + β ^ 2) % 2 = 1)
    (h1 : α ^ 2 - β ^ 2 = 17 * δ ^ 2) (h2 : α ^ 2 + β ^ 2 = γ ^ 2) : False := by
  have hs := oddsum4 hodd
  push_cast at hs
  have e1 := congrArg (fun z : ℤ => (z : ZMod 4)) h1
  push_cast at e1
  rw [show (17 : ZMod 4) = 1 by decide, one_mul] at e1
  obtain ⟨⟨hA, hB⟩, -⟩ := dec4a _ _ _ hs e1
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have := odd_of4 hA
    have : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    subst this; simp at *
  obtain ⟨m, n, hm1, hm2, hm3, hm4, -, -⟩ :=
    (show PythagoreanTriple α β |γ| by unfold PythagoreanTriple; linear_combination h2 - sq_abs γ)
      |>.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) (odd_of4 hA) (abs_pos.mpr hγ0)
  exact noSol (-6) 1 chkm6 (Int.isCoprime_iff_gcd_eq_one.mpr hm4) isCoprime_one_right
    (g := δ) (by rw [hm1, hm2] at h1; linear_combination h1)

/-- Branch `r = 17 α²`, `s = β²`, `r² - s² = f²`. -/
lemma caseI {α β f : ℤ} (hcop : IsCoprime (17 * α ^ 2) (β ^ 2)) (hodd : (17 * α ^ 2 + β ^ 2) % 2 = 1)
    (hr : 0 < 17 * α ^ 2) (hs : 0 < β ^ 2)
    (hf : (17 * α ^ 2) ^ 2 - (β ^ 2) ^ 2 = f ^ 2) : False := by
  have hsum := oddsum4 hodd
  push_cast at hsum
  rw [show (17 : ZMod 4) = 1 by decide, one_mul] at hsum
  have e1 := congrArg (fun z : ℤ => (z : ZMod 4)) hf
  push_cast at e1
  rw [show (17 : ZMod 4) = 1 by decide, one_mul] at e1
  obtain ⟨hB, hF⟩ := dec4b _ _ _ hsum e1
  obtain ⟨β', rfl⟩ : (2 : ℤ) ∣ β := Int.dvd_of_emod_eq_zero (even_of4 hB)
  obtain ⟨M, N, hM1, hM2, hM3, hM4, -, hM6⟩ :=
    (show PythagoreanTriple f ((2 * β') ^ 2) (17 * α ^ 2) by unfold PythagoreanTriple; linear_combination -hf)
      |>.coprime_classification'
      (Int.isCoprime_iff_gcd_eq_one.mp (coprime_of_sq_eq hcop (by linear_combination hf)))
      (odd_of4 hF) hr
  have hMN : M * N = 2 * β' ^ 2 := by linarith
  have hMNpos : 0 < M * N := by rw [hMN]; nlinarith [sq_nonneg β']
  have hMp : 0 < M := lt_of_le_of_ne hM6 (by rintro rfl; simp at hMNpos)
  have hNp : 0 < N := pos_of_mul_pos_right hMNpos hMp.le
  have hcMN : IsCoprime M N := Int.isCoprime_iff_gcd_eq_one.mpr hM4
  have key : ∀ a b : ℤ, IsCoprime (a ^ 2) (2 * b ^ 2) → a ^ 4 + 4 * b ^ 4 = 17 * α ^ 2 → False := by
    intro a b hab heq
    have h1 : IsCoprime a (2 * b ^ 2) := (IsCoprime.pow_left_iff two_pos).mp hab
    have hab' : IsCoprime a b := (IsCoprime.pow_right_iff two_pos).mp h1.of_mul_right_right
    exact noSol 0 2 chk0 hab' h1.of_mul_right_left (g := α) (by linear_combination heq)
  rcases splitp (p := 2) hcMN (by push_cast; exact hMN) hMp hNp with ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb⟩
  · push_cast at hb
    exact key a b (by rw [← ha, ← hb]; exact hcMN) (by rw [ha, hb] at hM3; linear_combination -hM3)
  · push_cast at ha
    exact key b a (by rw [← ha, ← hb]; exact hcMN.symm) (by rw [ha, hb] at hM3; linear_combination -hM3)

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma stepPQ (hp17 : p = 17) {a : ℕ} {P Q c₁ : ℤ} (hP : 0 < P) (hQ : 0 < Q) (hPodd : P % 2 = 1)
    (hPQ : Int.gcd P Q = 1) (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2)
    (hprod : P * Q = 2 * p * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + p * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * c' ^ 2 = d' ^ 2 := by
  have e17 : (p : ℤ) = 17 := by rw [hp17]; norm_num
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
    have hab : IsCoprime α β := by
      rw [hα, hβ] at hcop
      exact (IsCoprime.pow_right_iff two_pos).mp ((IsCoprime.pow_left_iff two_pos).mp hcop)
    have hodd' : (α ^ 2 + β ^ 2) % 2 = 1 := by rw [← hα, ← hβ]; exact hodd
    rw [hfac] at hf
    rcases splitp hsa hf (by linarith) (by linarith) with ⟨δ, γ, hδ, hγ⟩ | ⟨δ, γ, hδ, hγ⟩
    · rw [e17] at hγ
      exact caseIV hab hodd' (γ := γ) (δ := δ) (by rw [← hα, ← hβ]; exact hδ) (by rw [← hα, ← hβ]; exact hγ)
    · rw [e17] at hδ
      exact caseIII hab hodd' (γ := γ) (δ := δ) (by rw [← hα, ← hβ]; exact hδ) (by rw [← hα, ← hβ]; exact hγ)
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
      rw [e17] at hα
      have hf2 : r ^ 2 - s ^ 2 = f ^ 2 := by rw [hfac]; exact hf
      subst hα hβ
      exact caseI hcop hodd hr hs hf2

lemma stepAny (hp17 : p = 17) {a : ℕ} {P Q c₁ : ℤ} (hc₁ : c₁ ≠ 0) (hPQ : Int.gcd P Q = 1)
    (ha : (P ^ 2 + Q ^ 2 : ℤ) = (a : ℤ) ^ 2) (hprod : P * Q = 2 * p * c₁ ^ 2) :
    ∃ a' : ℕ, ∃ c' b' d' : ℤ, a' < a ∧ c' ≠ 0 ∧ (a' : ℤ) ^ 2 + p * c' ^ 2 = b' ^ 2 ∧
      (a' : ℤ) ^ 2 - p * c' ^ 2 = d' ^ 2 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < P * Q := by rw [hprod]; positivity
  have hpar : P % 2 = 1 ∨ Q % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    exact not_prime_dvd_both hPQ (by norm_num : (1 : ℤ) < 2) (by omega) (by omega)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases hpar with h | h
    · exact stepPQ hp17 hP hQ h hPQ ha hprod
    · exact stepPQ (c₁ := c₁) hp17 hQ hP h (by rw [Int.gcd_comm]; exact hPQ) (by linarith)
        (by rw [← hprod]; ring)
  · have hPQ' : Int.gcd (-P) (-Q) = 1 := by rw [Int.gcd_neg, Int.neg_gcd]; exact hPQ
    rcases hpar with h | h
    · exact stepPQ (c₁ := c₁) hp17 (neg_pos.mpr hP) (neg_pos.mpr hQ) (by omega) hPQ'
        (by linarith) (by rw [← hprod]; ring)
    · exact stepPQ (c₁ := c₁) hp17 (neg_pos.mpr hQ) (neg_pos.mpr hP) (by omega)
        (by rw [Int.gcd_comm]; exact hPQ') (by linarith) (by rw [← hprod]; ring)

/-- **Descent for 17**: there are no integers with `c ≠ 0` such that `a² + 17 c²` and
`a² - 17 c²` are both squares. -/
theorem descent17 (hp17 : p = 17) : ∀ a : ℕ, ∀ c b d : ℤ, c ≠ 0 →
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
  have h16 := m16 ((p : ℤ) : ZMod 16) ((a : ℤ) : ZMod 16) ((c : ℤ) : ZMod 16) (by rw [hp17]; decide)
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
  obtain ⟨a', c', b', d', hlt, hc', hb', hd'⟩ := stepAny hp17 hc₁ hPQ hsum hprod
  exact IH a' hlt c' b' d' hc' hb' hd'


end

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


lemma no_rat17 {p : ℕ} [Fact p.Prime] (hp17 : p = 17) {U V W : ℚ}
    (hV : U ^ 2 + p = V ^ 2) (hW : U ^ 2 - p = W ^ 2) : False := by
  have hU0 : (U.den : ℤ) ≠ 0 := by exact_mod_cast U.den_ne_zero
  have hV0 : (V.den : ℤ) ≠ 0 := by exact_mod_cast V.den_ne_zero
  have hW0 : (W.den : ℤ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  apply descent17 hp17 (U.num * V.den * W.den).natAbs (U.den * V.den * W.den)
    (V.num * U.den * W.den) (W.num * U.den * V.den) (mul_ne_zero (mul_ne_zero hU0 hV0) hW0)
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 + p * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((V.num * U.den * W.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num V]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hV
    exact_mod_cast key
  · rw [Int.natAbs_sq]
    have key : (((U.num * V.den * W.den) ^ 2 - p * (U.den * V.den * W.den) ^ 2 : ℤ) : ℚ) =
        (((W.num * U.den * V.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num U, ← Rat.mul_den_eq_num W]
      linear_combination ((U.den : ℚ) * V.den * W.den) ^ 2 * hW
    exact_mod_cast key

lemma y_eq_zero_cong17 {x y : ℚ} (h : (cong 17).Equation x y) : y = 0 := by
  have hF : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [equation_cong] at h
  by_contra hy
  apply no_rat17 (p := 17) rfl (U := (x ^ 2 + 17 ^ 2) / (2 * y))
    (V := (x ^ 2 + 2 * 17 * x - 17 ^ 2) / (2 * y)) (W := (x ^ 2 - 2 * 17 * x - 17 ^ 2) / (2 * y))
  · push_cast
    field_simp
    linear_combination (4 * (17 : ℚ)) * h
  · push_cast
    field_simp
    linear_combination (-4 * (17 : ℚ)) * h

lemma y_eq_zero_cong17_sq {k x y : ℚ} (hk : k ≠ 0) (h : (cong (17 * k ^ 2)).Equation x y) :
    y = 0 := by
  have := y_eq_zero_cong17 (by
    have h' := cong_scale hk h
    rwa [mul_div_assoc, div_self (pow_ne_zero 2 hk), mul_one] at h')
  exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hk)

/-- **Rank 0 for `n = 17k²`**: `E(ℚ) = {O, (0,0), (±17k², 0)}`. -/
theorem rank_cong17_sq {k : ℚ} (hk : k ≠ 0) :
    Module.finrank ℤ (cong (17 * k ^ 2)).Point = 0 :=
  have := finite_cong_of (fun _ _ h => y_eq_zero_cong17_sq hk h)
  finrank_eq_zero_of_finite _

theorem rank_cong17 : Module.finrank ℤ (cong 17).Point = 0 := by
  have h := rank_cong17_sq (k := 1) one_ne_zero
  rwa [one_pow, mul_one] at h

/-- **`17k²` is not a congruent number**; `k = 1`: `17` is not a congruent number. -/
theorem not_congruentNumber_17_mul_sq {k : ℕ} (hk : k ≠ 0) :
    ¬ CongruentNumber.congruentNumber (17 * k ^ 2) := by
  intro h
  obtain ⟨x, y, hxy, hy⟩ := point_of_congruent (by positivity) h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  exact hy (y_eq_zero_cong17_sq hk' (by push_cast at hxy; exact hxy))

theorem not_congruentNumber_17 : ¬ CongruentNumber.congruentNumber 17 := by
  simpa using not_congruentNumber_17_mul_sq (k := 1) one_ne_zero

end CongruentNumberSeventeen
