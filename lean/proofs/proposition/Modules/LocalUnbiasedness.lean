import ProductParseval
import DiagonalWeights

open scoped BigOperators

private def coordinateUnit {d : ℕ} (t j : Fin d) : ℂ := if t = j then 1 else 0

private theorem coordinateUnit_inner {d : ℕ} (t : Fin d) (x : Fin d → ℂ) :
    tensorCoordinateInner (coordinateUnit t) x = x t := by
  classical
  simp [tensorCoordinateInner,coordinateUnit,apply_ite star,ite_mul]

private theorem coordinateUnit_norm {d : ℕ} (t : Fin d) :
    (∑ j, Complex.normSq (coordinateUnit t j)) = 1 := by
  classical
  simp [coordinateUnit,apply_ite Complex.normSq]

private theorem sumRepeated {d : ℕ} (a b : Fin d → ℂ) :
    ∑ _ : Fin d, Complex.normSq (tensorCoordinateInner a b) =
      (d : ℝ) * Complex.normSq (tensorCoordinateInner a b) := by
  simp [nsmul_eq_mul]

theorem local_factor_tight_frame {n : ℕ} {dims : Fin n → ℕ}
    (b : ((r : Fin n) → Fin (dims r)) → (r : Fin n) → Fin (dims r) → ℂ)
    (orthonormal : ∀ i j, tensorCoordinateInner (localCoordinateProduct (b i))
        (localCoordinateProduct (b j)) = if i = j then 1 else 0)
    (bUnit : ∀ j r, (∑ t, Complex.normSq (b j r t)) = 1)
    (focus : Fin n) (focusPos : 0 < dims focus)
    (test : Fin (dims focus) → ℂ) (testUnit : (∑ t, Complex.normSq (test t)) = 1) :
    (∑ j, Complex.normSq (tensorCoordinateInner test (b j focus))) =
      (∏ r, (dims r : ℝ)) / (dims focus : ℝ) := by
  classical
  let probe (r : Fin n) (t : Fin (dims r)) : Fin (dims r) → ℂ :=
    if eq : r = focus then test ∘ Fin.cast (congrArg dims eq) else coordinateUnit t
  have focusEq (t : Fin (dims focus)) : probe focus t = test := by
    simp [probe,Function.comp_def]
  have unit (r : Fin n) (t : Fin (dims r)) : (∑ j, Complex.normSq (probe r t j)) = 1 := by
    by_cases h : r = focus
    · subst r
      simpa only [focusEq] using testUnit
    · simpa only [probe,dite_eq_right h] using coordinateUnit_norm t
  have average := averaged_product_parseval b orthonormal probe unit
  have split (j : (r : Fin n) → Fin (dims r)) :
    (∏ r, ∑ t, Complex.normSq (tensorCoordinateInner (probe r t) (b j r))) =
      (dims focus : ℝ) * Complex.normSq (tensorCoordinateInner test (b j focus)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ focus)]
    have rest : (∏ r ∈ Finset.univ.erase focus,
        ∑ t, Complex.normSq (tensorCoordinateInner (probe r t) (b j r))) = 1 := by
      apply Finset.prod_eq_one
      intro r hr
      have different := (Finset.mem_erase.mp hr).1
      simpa only [probe,dite_eq_right different,coordinateUnit_inner] using bUnit j r
    rw [rest,mul_one]
    simpa only [focusEq] using sumRepeated test (b j focus)
  rw [Finset.sum_congr rfl (fun j _ => split j), ← Finset.mul_sum] at average
  have nz : (dims focus : ℝ) ≠ 0 := by exact_mod_cast focusPos.ne'
  exact (eq_div_iff nz).2 ((mul_comm _ _).trans average)

theorem local_product_overlap_uniform {n : ℕ} {dims : Fin n → ℕ}
    (dimsPos : ∀ r, 0 < dims r)
    (b : ((r : Fin n) → Fin (dims r)) → (r : Fin n) → Fin (dims r) → ℂ)
    (orthonormal : ∀ i j, tensorCoordinateInner (localCoordinateProduct (b i))
        (localCoordinateProduct (b j)) = if i = j then 1 else 0)
    (bUnit : ∀ j r, (∑ t, Complex.normSq (b j r t)) = 1)
    (a : (r : Fin n) → Fin (dims r) → ℂ)
    (aUnit : ∀ r, (∑ t, Complex.normSq (a r t)) = 1)
    (unbiased : ∀ j, Complex.normSq (tensorCoordinateInner
      (localCoordinateProduct a) (localCoordinateProduct (b j))) =
        (∏ r, (dims r : ℝ))⁻¹) :
    ∀ r j, Complex.normSq (tensorCoordinateInner (a r) (b j r)) = (dims r : ℝ)⁻¹ := by
  classical
  intro focus
  let dimension : ℝ := ∏ r, (dims r : ℝ)
  have dPos (r : Fin n) : (0 : ℝ) < (dims r : ℝ) := by exact_mod_cast dimsPos r
  have totalPos : 0 < dimension := Finset.prod_pos (fun r _ => dPos r)
  let dRest := ∏ r ∈ (Finset.univ.erase focus), (dims r : ℝ)
  have restPos : 0 < dRest := Finset.prod_pos (fun r _ => dPos r)
  have dimensionSplit : (dims focus : ℝ) * dRest = dimension :=
    Finset.mul_prod_erase Finset.univ (fun r => (dims r : ℝ)) (Finset.mem_univ focus)
  let weight (j : (r : Fin n) → Fin (dims r)) (r : Fin n) :=
    Complex.normSq (tensorCoordinateInner (a r) (b j r))
  let rest (j : (r : Fin n) → Fin (dims r)) :=
    ∏ r ∈ Finset.univ.erase focus, weight j r
  have product (j : (r : Fin n) → Fin (dims r)) :
      weight j focus * rest j = dimension⁻¹ := by
    have h := unbiased j
    rw [local_inner_product,map_prod] at h
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ focus)).trans h
  have sumFocus : ∑ j, weight j focus = dimension / (dims focus : ℝ) :=
    local_factor_tight_frame b orthonormal bUnit focus (dimsPos focus) (a focus) (aUnit focus)
  let restProbe (r : Fin n) (t : Fin (dims r)) : Fin (dims r) → ℂ :=
    if r = focus then coordinateUnit t else a r
  have restProbeUnit (r : Fin n) (t : Fin (dims r)) :
      ∑ j, Complex.normSq (restProbe r t j) = 1 := by
    by_cases h : r = focus
    · simpa only [restProbe,ite_eq_left h] using coordinateUnit_norm t
    · simpa only [restProbe,ite_eq_right h] using aUnit r
  have otherSum := averaged_product_parseval b orthonormal restProbe restProbeUnit
  have otherSplit (j : (r : Fin n) → Fin (dims r)) :
    (∏ r, ∑ t, Complex.normSq (tensorCoordinateInner (restProbe r t) (b j r))) =
      dRest * rest j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ focus)]
    have focusSame : (∑ t, Complex.normSq (tensorCoordinateInner (restProbe focus t) (b j focus))) = 1 := by
      simpa only [restProbe,ite_eq_left rfl,coordinateUnit_inner] using bUnit j focus
    rw [focusSame,one_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have different := (Finset.mem_erase.mp hr).1
    simpa only [restProbe,ite_eq_right different,weight] using sumRepeated (a r) (b j r)
  rw [Finset.sum_congr rfl (fun j _ => otherSplit j), ← Finset.mul_sum] at otherSum
  have sumRest : ∑ j, rest j = (dims focus : ℝ) := by
    apply mul_left_cancel₀ restPos.ne'
    exact otherSum.trans (dimensionSplit.symm.trans (mul_comm _ _))
  have count : (Fintype.card ((r : Fin n) → Fin (dims r)) : ℝ) = dimension := by
    simp [dimension,Fintype.card_pi]
  exact product_overlap_equal (fun j => weight j focus) rest dimension (dims focus)
    totalPos (dPos focus) (fun _ => Complex.normSq_nonneg _) count product sumFocus sumRest
