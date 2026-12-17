import CoordinateParseval

open scoped BigOperators

def localCoordinateProduct {n : ℕ} {dims : Fin n → ℕ}
    (localVec : (r : Fin n) → Fin (dims r) → ℂ)
    (point : (r : Fin n) → Fin (dims r)) : ℂ :=
  ∏ r, localVec r (point r)

theorem local_inner_product {n : ℕ} {dims : Fin n → ℕ}
    (a b : (r : Fin n) → Fin (dims r) → ℂ) :
    tensorCoordinateInner (localCoordinateProduct a) (localCoordinateProduct b) =
      ∏ r, tensorCoordinateInner (a r) (b r) := by
  classical
  unfold tensorCoordinateInner localCoordinateProduct
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum
    (fun (r : Fin n) (j : Fin (dims r)) => star (a r j) * b r j)).symm

theorem local_normSq_product {n : ℕ} {dims : Fin n → ℕ}
    (a : (r : Fin n) → Fin (dims r) → ℂ) :
    (∑ point, Complex.normSq (localCoordinateProduct a point)) =
      ∏ r, ∑ j, Complex.normSq (a r j) := by
  classical
  simp only [localCoordinateProduct,map_prod]
  exact (Fintype.prod_sum (fun (r : Fin n) (j : Fin (dims r)) => Complex.normSq (a r j))).symm

theorem product_basis_parseval {n : ℕ} {dims : Fin n → ℕ}
    (b : ((r : Fin n) → Fin (dims r)) → (r : Fin n) → Fin (dims r) → ℂ)
    (orthonormal : ∀ i j, tensorCoordinateInner (localCoordinateProduct (b i))
        (localCoordinateProduct (b j)) = if i = j then 1 else 0)
    (a : (r : Fin n) → Fin (dims r) → ℂ)
    (aUnit : ∀ r, (∑ j, Complex.normSq (a r j)) = 1) :
    (∑ j, ∏ r, Complex.normSq (tensorCoordinateInner (a r) (b j r))) = 1 := by
  classical
  have parseval := tensorCoordinate_parseval (fun j => localCoordinateProduct (b j))
    orthonormal (localCoordinateProduct a)
  simpa only [local_inner_product,map_prod,local_normSq_product,aUnit,Finset.prod_const_one] using parseval

theorem averaged_product_parseval {n : ℕ} {dims : Fin n → ℕ}
    (b : ((r : Fin n) → Fin (dims r)) → (r : Fin n) → Fin (dims r) → ℂ)
    (orthonormal : ∀ i j, tensorCoordinateInner (localCoordinateProduct (b i))
        (localCoordinateProduct (b j)) = if i = j then 1 else 0)
    (probe : (r : Fin n) → Fin (dims r) → Fin (dims r) → ℂ)
    (probeUnit : ∀ r t, (∑ j, Complex.normSq (probe r t j)) = 1) :
    (∑ j, ∏ r, ∑ t, Complex.normSq (tensorCoordinateInner (probe r t) (b j r))) =
      ∏ r, (dims r : ℝ) := by
  classical
  calc
    _ = ∑ j, ∑ choice : (r : Fin n) → Fin (dims r),
          ∏ r, Complex.normSq (tensorCoordinateInner (probe r (choice r)) (b j r)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Fintype.prod_sum _
    _ = ∑ _choice : (r : Fin n) → Fin (dims r), (1 : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro choice _
      exact product_basis_parseval b orthonormal (fun r => probe r (choice r))
        (fun r => probeUnit r (choice r))
    _ = _ := by
      simp [Fintype.card_pi]
