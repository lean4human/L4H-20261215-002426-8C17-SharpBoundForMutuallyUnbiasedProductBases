import ProjectorPairing

open scoped BigOperators InnerProductSpace

theorem tensorEuclideanInner {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫_ℂ = tensorCoordinateInner v w := by
  rw [EuclideanSpace.inner_toLp_toLp,dotProduct,tensorCoordinateInner]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem frameProjectorSpan_dimension {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin d → ℂ)
    (spans : ∀ x : Fin d → ℂ, x ≠ 0 → ∃ j, tensorCoordinateInner x (v j) ≠ 0) :
    d ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j => frameProjector (v j)))) := by
  classical
  let P : ι → ProjectorSpace d := fun j => frameProjector (v j)
  let S := Submodule.span ℂ (Set.range P)
  let k := Module.finrank ℂ S
  change d ≤ k
  by_contra! small
  obtain ⟨basis,byRange,spansBasis,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range P)
  choose idx idxEq using byRange
  let W := Submodule.span ℂ (Set.range (fun i : Fin k => WithLp.toLp 2 (v (idx i))))
  have rankW : Module.finrank ℂ W ≤ k := by
    change Set.finrank ℂ (Set.range (fun i : Fin k => WithLp.toLp 2 (v (idx i)))) ≤ k
    simpa only [Fintype.card_fin] using finrank_range_le_card
      (R := ℂ) (fun i : Fin k => WithLp.toLp 2 (v (idx i)))
  have dimension := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at dimension
  have pos : 0 < Module.finrank ℂ Wᗮ := by omega
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos pos
  obtain ⟨x,xNZ⟩ := exists_ne (0 : Wᗮ)
  let u : Fin d → ℂ := WithLp.ofLp (x : EuclideanSpace ℂ (Fin d))
  have eqU : WithLp.toLp 2 u = (x : EuclideanSpace ℂ (Fin d)) := WithLp.toLp_ofLp _ _
  have uNZ : u ≠ 0 := by
    intro h
    apply xNZ
    apply Subtype.ext
    rw [← eqU,h]
    rfl
  have selectedOrth (i : Fin k) : tensorCoordinateInner (v (idx i)) u = 0 := by
    rw [← tensorEuclideanInner,eqU]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) x.prop
  have extendOrth : S ≤ (ℂ ∙ frameProjector u)ᗮ := by
    unfold S
    rw [← spansBasis]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change basis i ∈ (ℂ ∙ frameProjector u)ᗮ
    rw [← idxEq i]
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [frameProjector_inner,selectedOrth, map_zero,Complex.ofReal_zero]
  obtain ⟨j,nonzero⟩ := spans u uNZ
  have bad := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (extendOrth (Submodule.subset_span (Set.mem_range_self j)))
  change ⟪frameProjector u, frameProjector (v j)⟫_ℂ = 0 at bad
  rw [frameProjector_inner] at bad
  exact nonzero (Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp bad))

theorem centeredFrameSpan_dimension {d : ℕ} {ι : Type*} [Fintype ι] (dPos : 0 < d)
    (v : ι → Fin d → ℂ)
    (spans : ∀ x : Fin d → ℂ, x ≠ 0 → ∃ j, tensorCoordinateInner x (v j) ≠ 0) :
    d-1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j => centeredFrameProjector (v j)))) := by
  let U := Submodule.span ℂ (Set.range (fun j => centeredFrameProjector (v j)))
  let I := ℂ ∙ frameIdentity d
  have idNe : frameIdentity d ≠ 0 := by
    intro h
    have same := frameIdentity_inner_self d
    rw [h,inner_zero_left] at same
    exact (Nat.cast_ne_zero.mpr dPos.ne' : (d : ℂ) ≠ 0) same.symm
  have contained : Submodule.span ℂ (Set.range (fun j => frameProjector (v j))) ≤ U ⊔ I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨centeredFrameProjector (v j),Submodule.subset_span (Set.mem_range_self j),
      ((d : ℂ)⁻¹) • frameIdentity d,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),?_⟩
    simp [centeredFrameProjector]
  have lower := frameProjectorSpan_dimension v spans
  have subBound := Submodule.finrank_mono contained
  have dimension := Submodule.finrank_sup_add_finrank_inf_eq U I
  have dimI : Module.finrank ℂ I = 1 := finrank_span_singleton idNe
  rw [dimI] at dimension
  change d-1 ≤ Module.finrank ℂ U
  omega
