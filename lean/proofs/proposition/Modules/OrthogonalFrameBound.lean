import FrameDimension

open scoped BigOperators InnerProductSpace DirectSum

private theorem frameSubspace_orthogonal_span {d : ℕ}
    {α β : Type*} (v : α → ProjectorSpace d) (w : β → ProjectorSpace d)
    (cross : ∀ i j, ⟪v i,w j⟫_ℂ = 0) :
    Submodule.span ℂ (Set.range w) ≤ (Submodule.span ℂ (Set.range v))ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply (Submodule.mem_orthogonal' _ _).mpr
  have inside : Submodule.span ℂ (Set.range v) ≤ (ℂ ∙ w j)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (cross i j)
  intro u hu
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (inside hu)

theorem orthogonalFrameCount_bound {d count : ℕ} {ι : Type*} [Fintype ι] (dTwo : 2 ≤ d)
    (v : Fin count → ι → Fin d → ℂ)
    (units : ∀ b j, ∑ t, Complex.normSq (v b j t) = 1)
    (spans : ∀ b (x : Fin d → ℂ), x ≠ 0 → ∃ j, tensorCoordinateInner x (v b j) ≠ 0)
    (cross : ∀ b c, b ≠ c → ∀ i j,
      Complex.normSq (tensorCoordinateInner (v b i) (v c j)) = (d : ℝ)⁻¹) :
    count ≤ d+1 := by
  classical
  have dPos : 0 < d := by omega
  let center (b : Fin count) (j : ι) := centeredFrameProjector (v b j)
  let S (b : Fin count) := Submodule.span ℂ (Set.range (center b))
  let I : Submodule ℂ (ProjectorSpace d) := ℂ ∙ frameIdentity d
  let V : Option (Fin count) → Submodule ℂ (ProjectorSpace d) := fun b => b.elim I S
  have crossSpaces {b c : Fin count} (neq : b ≠ c) : S c ≤ (S b)ᗮ :=
    frameSubspace_orthogonal_span (center b) (center c) fun i j =>
      centeredFrameProjector_cross_orthogonal _ _ dPos (units b i) (units c j) (cross b c neq i j)
  have traceZero (b : Fin count) : S b ≤ Iᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (centeredFrameProjector_orthogonal_identity (v b j) dPos (units b j))
  have orthogonal : OrthogonalFamily ℂ (fun b => V b) (fun b => (V b).subtypeₗᵢ) := by
    intro b c different x y
    change ⟪(x : ProjectorSpace d),(y : ProjectorSpace d)⟫_ℂ = 0
    cases b with
    | none =>
      cases c with
      | none => exact (different rfl).elim
      | some c => exact Submodule.inner_right_of_mem_orthogonal x.prop (traceZero c y.prop)
    | some b =>
      cases c with
      | none => exact Submodule.inner_left_of_mem_orthogonal y.prop (traceZero b x.prop)
      | some c =>
        exact Submodule.inner_right_of_mem_orthogonal x.prop
          (crossSpaces (fun eq => different (congrArg some eq)) y.prop)
  have dimSum := LinearMap.finrank_le_finrank_of_injective
    (orthogonal.independent.dfinsupp_lsum_injective)
  change Module.finrank ℂ (⨁ i : Option (Fin count), V i) ≤ _ at dimSum
  rw [Module.finrank_directSum,finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin] at dimSum
  rw [Fintype.sum_option] at dimSum
  change Module.finrank ℂ I + (∑ b, Module.finrank ℂ (S b)) ≤ d*d at dimSum
  have idNe : frameIdentity d ≠ 0 := by
    intro h
    have same := frameIdentity_inner_self d
    rw [h,inner_zero_left] at same
    exact (Nat.cast_ne_zero.mpr dPos.ne' : (d : ℂ) ≠ 0) same.symm
  have idDimension : Module.finrank ℂ I = 1 := finrank_span_singleton idNe
  rw [idDimension] at dimSum
  have individual (b : Fin count) : d-1 ≤ Module.finrank ℂ (S b) :=
    centeredFrameSpan_dimension dPos (v b) (spans b)
  have sumLower : count*(d-1) ≤ ∑ b, Module.finrank ℂ (S b) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
      (fun b (_ : b ∈ Finset.univ) => individual b)
  have bound : count*(d-1) ≤ (d+1)*(d-1) := by
    have expand : (d+1)*(d-1)+1 = d*d := by
      have succ : d-1+1=d := by omega
      nlinarith
    omega
  exact (Nat.le_of_mul_le_mul_right bound (by omega))
