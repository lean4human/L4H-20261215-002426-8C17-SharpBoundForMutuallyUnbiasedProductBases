import CoordinateParseval

open scoped BigOperators InnerProductSpace

abbrev ProjectorSpace (d : ℕ) := EuclideanSpace ℂ (Fin d × Fin d)

def frameProjector {d : ℕ} (v : Fin d → ℂ) : ProjectorSpace d :=
  WithLp.toLp 2 fun ij => v ij.1 * star (v ij.2)

def frameIdentity (d : ℕ) : ProjectorSpace d :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then 1 else 0

noncomputable def centeredFrameProjector {d : ℕ} (v : Fin d → ℂ) : ProjectorSpace d :=
  frameProjector v - ((d : ℂ)⁻¹) • frameIdentity d

theorem frameProjector_inner {d : ℕ} (v w : Fin d → ℂ) :
    ⟪frameProjector v, frameProjector w⟫_ℂ =
      (Complex.normSq (tensorCoordinateInner v w) : ℂ) := by
  classical
  rw [frameProjector,frameProjector,EuclideanSpace.inner_toLp_toLp]
  rw [← Complex.mul_conj, ← Complex.star_def]
  simp only [dotProduct,Pi.star_apply,tensorCoordinateInner,Fintype.sum_prod_type,star_sum,star_mul,star_star]
  conv_rhs => rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frameIdentity_inner_projector {d : ℕ} (v : Fin d → ℂ) :
    ⟪frameIdentity d, frameProjector v⟫_ℂ =
      ((∑ j, Complex.normSq (v j)) : ℂ) := by
  classical
  rw [frameIdentity,frameProjector,EuclideanSpace.inner_toLp_toLp,dotProduct,Fintype.sum_prod_type]
  change (∑ i, ∑ j, (v i * star (v j)) * star (if i=j then (1 : ℂ) else 0)) = _
  simp only [apply_ite star,star_one,star_zero,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Complex.star_def,Complex.mul_conj]

theorem frameIdentity_inner_self (d : ℕ) :
    ⟪frameIdentity d, frameIdentity d⟫_ℂ = (d : ℂ) := by
  classical
  rw [frameIdentity,EuclideanSpace.inner_toLp_toLp,dotProduct,Fintype.sum_prod_type]
  simp

theorem centeredFrameProjector_orthogonal_identity {d : ℕ} (v : Fin d → ℂ)
    (pos : 0 < d) (unit : ∑ j, Complex.normSq (v j) = 1) :
    ⟪frameIdentity d, centeredFrameProjector v⟫_ℂ = 0 := by
  have nz : (d : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [centeredFrameProjector,inner_sub_right,inner_smul_right,
    frameIdentity_inner_projector,← Complex.ofReal_sum,unit,Complex.ofReal_one,frameIdentity_inner_self,
    inv_mul_cancel₀ nz,sub_self]

theorem centeredFrameProjector_cross_orthogonal {d : ℕ} (v w : Fin d → ℂ)
    (pos : 0 < d) (vUnit : ∑ j, Complex.normSq (v j) = 1)
    (wUnit : ∑ j, Complex.normSq (w j) = 1)
    (overlap : Complex.normSq (tensorCoordinateInner v w) = (d : ℝ)⁻¹) :
    ⟪centeredFrameProjector v, centeredFrameProjector w⟫_ℂ = 0 := by
  nth_rw 1 [centeredFrameProjector]
  rw [inner_sub_left,inner_smul_left,
    centeredFrameProjector_orthogonal_identity w pos wUnit,mul_zero,sub_zero]
  rw [centeredFrameProjector,inner_sub_right,inner_smul_right,frameProjector_inner,overlap,Complex.ofReal_inv]
  have innerIdentity : ⟪frameProjector v, frameIdentity d⟫_ℂ = 1 := by
    rw [← inner_conj_symm,frameIdentity_inner_projector,← Complex.ofReal_sum,vUnit,Complex.ofReal_one,map_one]
  rw [innerIdentity,mul_one,Complex.ofReal_natCast,sub_self]
