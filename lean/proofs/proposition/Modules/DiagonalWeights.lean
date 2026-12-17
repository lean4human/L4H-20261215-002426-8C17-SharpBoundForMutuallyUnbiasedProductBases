import Mathlib

open scoped BigOperators

theorem sum_reciprocal_equality {ι : Type*} [Fintype ι] (weights : ι → ℝ)
    (positive : ∀ i, 0 < weights i) (d : ℝ) (dPositive : 0 < d)
    (sumWeights : ∑ i, weights i = (Fintype.card ι : ℝ)/d)
    (sumInverse : ∑ i, (weights i)⁻¹ = (Fintype.card ι : ℝ)*d) :
    ∀ i, weights i = d⁻¹ := by
  classical
  let energy (i : ι) := (d * weights i-1)^2 / weights i
  have each (i : ι) : 0 ≤ energy i := div_nonneg (sq_nonneg _) (positive i).le
  have expand (i : ι) : energy i = d^2 * weights i - 2*d + (weights i)⁻¹ := by
    dsimp [energy]
    field_simp [(positive i).ne']
    ring
  have zero : ∑ i, energy i = 0 := by
    simp_rw [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [sumWeights,sumInverse]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have root : (d : ℝ) ≠ 0 := dPositive.ne'
    field_simp
    ring
  intro i
  have eq : energy i = 0 := le_antisymm
    (zero ▸ Finset.single_le_sum (fun j _ => each j) (Finset.mem_univ i)) (each i)
  have v : d * weights i - 1 = 0 := by
    have hd : (d * weights i-1)^2 = 0 := (div_eq_zero_iff.mp eq).resolve_right (positive i).ne'
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hd)).elim id id
  rw [← one_div]
  apply (eq_div_iff dPositive.ne').2
  nlinarith only [v]

theorem product_overlap_equal {ι : Type*} [Fintype ι]
    (localWeight otherWeight : ι → ℝ) (dimension localDimension : ℝ)
    (dimensionPositive : 0 < dimension) (localPositive : 0 < localDimension)
    (weightNonnegative : ∀ j, 0 ≤ localWeight j)
    (card : (Fintype.card ι : ℝ) = dimension)
    (product : ∀ j, localWeight j * otherWeight j = dimension⁻¹)
    (sumLocal : ∑ j, localWeight j = dimension / localDimension)
    (sumOther : ∑ j, otherWeight j = localDimension) :
    ∀ j, localWeight j = localDimension⁻¹ := by
  have positive (j : ι) : 0 < localWeight j := by
    refine lt_of_le_of_ne (weightNonnegative j) fun zero => ?_
    have h := product j
    rw [← zero,zero_mul] at h
    exact (inv_ne_zero dimensionPositive.ne') h.symm
  have inverse (j : ι) : (localWeight j)⁻¹ = dimension * otherWeight j := by
    calc
      _ = (localWeight j)⁻¹ * (dimension * (localWeight j * otherWeight j)) := by
        rw [product,mul_inv_cancel₀ dimensionPositive.ne',mul_one]
      _ = dimension * ((localWeight j)⁻¹ * localWeight j) * otherWeight j := by ring
      _ = _ := by rw [inv_mul_cancel₀ (positive j).ne',mul_one]
  apply sum_reciprocal_equality localWeight positive localDimension localPositive
  · simpa only [card] using sumLocal
  · simp_rw [inverse, ← Finset.mul_sum, sumOther, card]
