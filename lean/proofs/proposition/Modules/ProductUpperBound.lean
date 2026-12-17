import Target
import LocalUnbiasedness
import OrthogonalFrameBound

open scoped BigOperators

private theorem locally_spanning_of_tight {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin d → ℂ) (value : ℝ) (valuePos : 0 < value)
    (tight : ∀ x : Fin d → ℂ, (∑ t, Complex.normSq (x t)) = 1 →
      (∑ j, Complex.normSq (tensorCoordinateInner x (v j))) = value) :
    ∀ x : Fin d → ℂ, x ≠ 0 → ∃ j, tensorCoordinateInner x (v j) ≠ 0 := by
  classical
  intro x nonzero
  by_contra! zero
  let s := ∑ t, Complex.normSq (x t)
  have positive : 0 < s := by
    apply Finset.sum_pos'
    · intro t _
      exact Complex.normSq_nonneg _
    · obtain ⟨t,ht⟩ : ∃ t, x t ≠ 0 := by
        by_contra! all
        exact nonzero (funext all)
      exact ⟨t,Finset.mem_univ _,Complex.normSq_pos.mpr ht⟩
  let scale : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  let u (t : Fin d) : ℂ := scale * x t
  have scaleNorm : Complex.normSq scale = s⁻¹ := by
    simp only [scale,Complex.ofReal_inv,Complex.normSq_inv,Complex.normSq_ofReal,
      Real.mul_self_sqrt positive.le]
  have unit : ∑ t, Complex.normSq (u t) = 1 := by
    simp_rw [u,Complex.normSq_mul,← Finset.mul_sum,scaleNorm]
    exact inv_mul_cancel₀ positive.ne'
  have innerFactor (j : ι) : tensorCoordinateInner u (v j) = 0 := by
    calc
      _ = star scale * tensorCoordinateInner x (v j) := by
        unfold tensorCoordinateInner
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [show u k = scale * x k from rfl, star_mul]
        ring
      _ = 0 := by rw [zero j,mul_zero]
  have sum := tight u unit
  simp only [innerFactor,map_zero,Finset.sum_const_zero] at sum
  exact valuePos.ne' sum.symm

theorem muProductHasBases_bound {n : ℕ} (dims : Fin n → ℕ) (focus : Fin n)
    (dTwo : ∀ r, 2 ≤ dims r) {count : ℕ} (existsBases : muProductHasBases dims count) :
    count ≤ dims focus + 1 := by
  classical
  obtain ⟨B,ortho,product,unbiased⟩ := existsBases
  choose factors factorsUnit factorization using product
  have repr (b : Fin count) (i : (r : Fin n) → Fin (dims r)) :
      localCoordinateProduct (factors b i) = B b i := (funext (factorization b i)).symm
  have orthoProduct (b : Fin count) (i j : (r : Fin n) → Fin (dims r)) :
      tensorCoordinateInner (localCoordinateProduct (factors b i))
        (localCoordinateProduct (factors b j)) = if i = j then 1 else 0 := by
    rw [repr,repr]
    exact ortho b i j
  have positive (r : Fin n) : 0 < dims r := by have := dTwo r; omega
  have realPositive (r : Fin n) : 0 < (dims r : ℝ) := by exact_mod_cast positive r
  let V (b : Fin count) (i : (r : Fin n) → Fin (dims r)) := factors b i focus
  refine orthogonalFrameCount_bound (dTwo focus) V (fun b i => factorsUnit b i focus) ?_ ?_
  · intro b
    let value : ℝ := (∏ r, (dims r : ℝ)) / (dims focus : ℝ)
    have valuePositive : 0 < value := div_pos (Finset.prod_pos (fun r _ => realPositive r)) (realPositive focus)
    exact locally_spanning_of_tight (V b) value valuePositive
      (local_factor_tight_frame (factors b) (orthoProduct b) (factorsUnit b) focus (positive focus))
  · intro b c diff i
    have glob (j : (r : Fin n) → Fin (dims r)) :
        Complex.normSq (tensorCoordinateInner
          (localCoordinateProduct (factors b i)) (localCoordinateProduct (factors c j))) =
            (∏ r, (dims r : ℝ))⁻¹ := by
      rw [repr,repr]
      simpa only [Nat.cast_prod,one_div,tensorCoordinateInner,muProductInner] using unbiased b c diff i j
    exact local_product_overlap_uniform positive (factors c) (orthoProduct c) (factorsUnit c)
      (factors b i) (factorsUnit b i) glob focus
