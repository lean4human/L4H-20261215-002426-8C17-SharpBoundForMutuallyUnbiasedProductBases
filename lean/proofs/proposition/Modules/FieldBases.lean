import PhaseOverlap

open scoped BigOperators

noncomputable def mubFieldWeight (F : Type*) [Fintype F] : ℝ :=
  (Real.sqrt (Fintype.card F))⁻¹

theorem mubFieldWeight_sq (F : Type*) [Fintype F] :
    mubFieldWeight F ^ 2 = (Fintype.card F : ℝ)⁻¹ := by
  rw [mubFieldWeight, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem mubWeight_normSq (F : Type*) [Fintype F] :
    Complex.normSq (mubFieldWeight F : ℂ) = (Fintype.card F : ℝ)⁻¹ := by
  rw [Complex.normSq_ofReal, ← pow_two, mubFieldWeight_sq]

def mubLocalInner {D : Type*} [Fintype D] (u v : D → ℂ) : ℂ :=
  ∑ x, star (u x) * v x

noncomputable def mubFieldBasis {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Q : F → F → ℂ) : Option F → F → F → ℂ
  | none, b, x => if x = b then 1 else 0
  | some m, b, x => (mubFieldWeight F : ℂ) * (Q m x * mubCharacter F (x * b))

theorem mubFieldBasis_inner {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Q : F → F → ℂ)
    (hUnit : ∀ m x, ‖Q m x‖ = 1)
    (hPhase : ∀ m x t, Q m (x + t) = Q m x * Q m t * mubCharacter F (m * t * x)) :
    (∀ k b c, mubLocalInner (mubFieldBasis Q k b) (mubFieldBasis Q k c) =
      if b = c then 1 else 0) ∧
    (∀ k l, k ≠ l → ∀ b c,
      Complex.normSq (mubLocalInner (mubFieldBasis Q k b) (mubFieldBasis Q l c)) =
        (Fintype.card F : ℝ)⁻¹) := by
  have cardNe : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  have hstar (z : ℂ) : star ((mubFieldWeight F : ℂ) * z) =
      (mubFieldWeight F : ℂ) * star z := by
    rw [star_mul, mul_comm]
    change (starRingEnd ℂ) (mubFieldWeight F : ℂ) * star z = _
    rw [Complex.conj_ofReal]
  have weighted (m n b c : F) :
      mubLocalInner (mubFieldBasis Q (some m) b) (mubFieldBasis Q (some n) c) =
        ((Fintype.card F : ℝ)⁻¹ : ℝ) *
          (∑ x : F, star (Q m x * mubCharacter F (x * b)) *
            (Q n x * mubCharacter F (x * c))) := by
    simp only [mubLocalInner, mubFieldBasis, hstar, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mubFieldWeight_sq]
    push_cast
    ring
  have hflat (m b x : F) :
      Complex.normSq (mubFieldBasis Q (some m) b x) = (Fintype.card F : ℝ)⁻¹ := by
    rw [mubFieldBasis, map_mul, map_mul, mubWeight_normSq, mubNormSq_one (hUnit m x),
      mubNormSq_one (AddChar.norm_apply (mubCharacter F) _), mul_one, mul_one]
  have hcoord (l : Option F) (b c : F) :
      mubLocalInner (mubFieldBasis Q none b) (mubFieldBasis Q l c) = mubFieldBasis Q l c b := by
    simp [mubLocalInner, mubFieldBasis]
  have hswap (u v : F → ℂ) : mubLocalInner u v = star (mubLocalInner v u) := by
    simp_rw [mubLocalInner, star_sum, star_mul, star_star]
  constructor
  · intro k b c
    cases k with
    | none => rw [hcoord, mubFieldBasis]
    | some m =>
      rw [weighted, (mubPhase_overlap Q hUnit hPhase m m b c).1 rfl]
      split_ifs with h
      · norm_cast
        exact inv_mul_cancel₀ cardNe
      · exact mul_zero _
  · intro k l hkl b c
    cases k with
    | none =>
      cases l with
      | none => exact (hkl rfl).elim
      | some n => rw [hcoord, hflat]
    | some m =>
      cases l with
      | none =>
        rw [hswap]
        change Complex.normSq ((starRingEnd ℂ) _) = _
        rw [Complex.normSq_conj, hcoord, hflat]
      | some n =>
        have hmn : m ≠ n := fun h => hkl (congrArg some h)
        rw [weighted, map_mul, Complex.normSq_ofReal,
          (mubPhase_overlap Q hUnit hPhase m n b c).2 hmn]
        rw [mul_assoc, inv_mul_cancel₀ cardNe, mul_one]
