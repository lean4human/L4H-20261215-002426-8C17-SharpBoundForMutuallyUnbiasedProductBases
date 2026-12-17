import Mathlib
import CommonEigen

open scoped BigOperators

noncomputable def mubCharacter (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  AddChar.FiniteField.primitiveChar_to_Complex F

theorem mubCharacter_orthogonal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) :
    ∑ x : F, mubCharacter F (x * b) = if b = 0 then (Fintype.card F : ℂ) else 0 := by
  simpa only [mubCharacter, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift b (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)

noncomputable def mubTranslation {F : Type*} [Field F] [Fintype F] (m t : F) :
    (F → ℂ) →ₗ[ℂ] (F → ℂ) where
  toFun f x := mubCharacter F (-(m * t * x)) * f (x + t)
  map_add' f g := by ext x; change _ * (f _ + g _) = _; rw [mul_add]; rfl
  map_smul' a f := by
    ext x
    change _ * (a * f _) = a * (_ * f _)
    ring

theorem mubTranslation_commute {F : Type*} [Field F] [Fintype F] (m s t : F) :
    Commute (mubTranslation m s) (mubTranslation m t) := by
  apply LinearMap.ext
  intro f
  funext x
  change mubCharacter F (-(m * s * x)) *
      (mubCharacter F (-(m * t * (x + s))) * f (x + s + t)) =
    mubCharacter F (-(m * t * x)) *
      (mubCharacter F (-(m * s * (x + t))) * f (x + t + s))
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2 <;> ring

theorem mubPhase_exists {F : Type*} [Field F] [Fintype F] (m : F) :
    ∃ Q : F → ℂ, (∀ x, ‖Q x‖ = 1) ∧
      ∀ x t, Q (x + t) = Q x * Q t * mubCharacter F (m * t * x) := by
  classical
  obtain ⟨v, -, hv, he⟩ := mubCommonEigenvector (mubTranslation m)
    (mubTranslation_commute m) Finset.univ ⊤ (by exact top_ne_bot) (by simp [Set.MapsTo])
  have hval (t : F) : ∃ a : ℂ, ∀ x : F,
      mubCharacter F (-(m * t * x)) * v (x + t) = a * v x := by
    obtain ⟨a, ha⟩ := he t (Finset.mem_univ t)
    exact ⟨a, fun x => congrFun ha x⟩
  have hzero (t : F) {a : ℂ} (ha : ∀ x : F,
      mubCharacter F (-(m * t * x)) * v (x + t) = a * v x) :
      v t = a * v 0 := by simpa using ha 0
  have hv0 : v 0 ≠ 0 := by
    intro hz
    apply hv
    funext t
    obtain ⟨a, ha⟩ := hval t
    simpa [hz] using hzero t ha
  let Q (x : F) : ℂ := v x / v 0
  have hQ (x t : F) : Q (x + t) = Q x * Q t * mubCharacter F (m * t * x) := by
    obtain ⟨a, ha⟩ := hval t
    have hmul : mubCharacter F (m * t * x) * mubCharacter F (-(m * t * x)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hvadd : v (x + t) = mubCharacter F (m * t * x) * (a * v x) := by
      rw [← ha x, ← mul_assoc, hmul, one_mul]
    dsimp [Q]
    rw [hvadd, hzero t ha, mul_div_cancel_right₀ _ hv0]
    ring
  let normQ : AddChar F ℝ :=
    { toFun := fun x => ‖Q x‖
      map_zero_eq_one' := by simp [Q, hv0]
      map_add_eq_mul' := fun x t => by rw [hQ, norm_mul, norm_mul, AddChar.norm_apply, mul_one] }
  refine ⟨Q, fun x => ?_, hQ⟩
  have h : ‖‖Q x‖‖ = 1 := AddChar.norm_apply normQ x
  rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
