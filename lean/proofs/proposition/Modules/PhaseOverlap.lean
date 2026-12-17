import FieldPhases

open scoped BigOperators

theorem mubStar_mul_self {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  change z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj, ← Complex.sq_norm, h, one_pow, Complex.ofReal_one]

theorem mubNormSq_one {z : ℂ} (h : ‖z‖ = 1) : Complex.normSq z = 1 := by
  rw [← Complex.sq_norm, h, one_pow]

theorem mubPhase_sum_normSq {F : Type*} [Field F] [Fintype F] (P : F → ℂ) {a : F}
    (ha : a ≠ 0) (hUnit : ∀ x, ‖P x‖ = 1)
    (hAdd : ∀ x t, P (x + t) = P x * P t * mubCharacter F (a * t * x)) :
    Complex.normSq (∑ x, P x) = (Fintype.card F : ℝ) := by
  classical
  have h0 : P 0 = 1 := by
    have h := hAdd 0 0
    simp only [add_zero, mul_zero, AddChar.map_zero_eq_one, mul_one] at h
    have hp : P 0 ≠ 0 := by
      intro he
      simpa [he] using hUnit 0
    exact mul_left_cancel₀ hp (by rw [← h, mul_one])
  have shift (x : F) : ∑ t : F, P (x + t) = ∑ t : F, P t :=
    Equiv.sum_comp (Equiv.addLeft x) P
  have pair (x t : F) : star (P x) * P (x + t) =
      P t * mubCharacter F (x * (a * t)) := by
    rw [hAdd, show a * t * x = x * (a * t) by ring,
      ← mul_assoc, ← mul_assoc, mubStar_mul_self (hUnit x), one_mul]
  have h : star (∑ x, P x) * (∑ x, P x) = (Fintype.card F : ℂ) := by
    simp only [star_sum, Finset.sum_mul]
    calc
      (∑ x, star (P x) * ∑ t, P t) = ∑ x, ∑ t, star (P x) * P (x + t) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.mul_sum, shift]
      _ = ∑ t, P t * ∑ x, mubCharacter F (x * (a * t)) := by
        rw [Finset.sum_comm]
        simp_rw [pair, Finset.mul_sum]
      _ = _ := by
        simp [mubCharacter_orthogonal, mul_eq_zero, ha, h0]
  have hc : (↑(Complex.normSq (∑ x, P x)) : ℂ) = (Fintype.card F : ℂ) := by
    rw [← Complex.mul_conj, mul_comm]
    exact h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_natCast] using hc)

theorem mubPhase_overlap {F : Type*} [Field F] [Fintype F] [DecidableEq F] (Q : F → F → ℂ)
    (hUnit : ∀ m x, ‖Q m x‖ = 1)
    (hPhase : ∀ m x t, Q m (x + t) = Q m x * Q m t * mubCharacter F (m * t * x))
    (m n b c : F) :
    let P := fun x => star (Q m x * mubCharacter F (x * b)) *
      (Q n x * mubCharacter F (x * c))
    (m = n → ∑ x, P x = if b = c then (Fintype.card F : ℂ) else 0) ∧
    (m ≠ n → Complex.normSq (∑ x, P x) = (Fintype.card F : ℝ)) := by
  classical
  have hstar (x : F) : (starRingEnd ℂ) (mubCharacter F x) = mubCharacter F (-x) := by
    apply mul_right_cancel₀ (show mubCharacter F x ≠ 0 from by
      intro h
      have := AddChar.norm_apply (mubCharacter F) x
      simp [h] at this)
    change star (mubCharacter F x) * mubCharacter F x = _
    rw [mubStar_mul_self (AddChar.norm_apply (mubCharacter F) x),
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  let P := fun x => star (Q m x * mubCharacter F (x * b)) *
    (Q n x * mubCharacter F (x * c))
  change (m = n → ∑ x, P x = if b = c then (Fintype.card F : ℂ) else 0) ∧
    (m ≠ n → Complex.normSq (∑ x, P x) = (Fintype.card F : ℝ))
  have expand (x : F) : P x =
      star (Q m x) * Q n x * mubCharacter F (x * (c - b)) := by
    dsimp [P]
    rw [map_mul, hstar, show x * (c - b) = -(x * b) + x * c by ring,
      AddChar.map_add_eq_mul]
    ring
  constructor
  · intro hmn
    simp_rw [expand, hmn, mubStar_mul_self (hUnit n _), one_mul]
    rw [mubCharacter_orthogonal]
    simp [sub_eq_zero, eq_comm]
  · intro hmn
    apply mubPhase_sum_normSq P (a := n - m) (sub_ne_zero.mpr hmn.symm)
    · intro x
      rw [expand, norm_mul, norm_mul, norm_star, hUnit, hUnit, AddChar.norm_apply, one_mul,
        one_mul]
    · intro x t
      rw [expand, expand, expand, hPhase, hPhase]
      have hstar' (a : F) : star (mubCharacter F a) = mubCharacter F (-a) := hstar a
      simp only [star_mul, hstar']
      rw [show (x + t) * (c - b) = x * (c - b) + t * (c - b) by ring,
        show (n - m) * t * x = -(m * t * x) + n * t * x by ring]
      simp only [AddChar.map_add_eq_mul]
      ring
