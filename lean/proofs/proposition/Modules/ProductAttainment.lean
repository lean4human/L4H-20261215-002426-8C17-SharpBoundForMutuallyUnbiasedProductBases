import Target
import FieldBases
import ProductParseval

open scoped BigOperators

theorem mubPrimePower_bases (d : ℕ) (hd : muProductPrimePower d) :
    ∃ B : Fin (d + 1) → Fin d → Fin d → ℂ,
      (∀ a i j, mubLocalInner (B a i) (B a j) = if i = j then 1 else 0) ∧
      (∀ a b, a ≠ b → ∀ i j,
        Complex.normSq (mubLocalInner (B a i) (B b j)) = (d : ℝ)⁻¹) := by
  classical
  obtain ⟨p, k, hp, hk, hd⟩ := hd
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega : k ≠ 0), hd]
  let coord : Fin d ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let labels : Fin (d + 1) ≃ Option F :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, hcard])).symm
  choose Q hUnit hPhase using (fun m : F => mubPhase_exists m)
  obtain ⟨hSame, hDiff⟩ := mubFieldBasis_inner Q hUnit hPhase
  let B (a : Fin (d + 1)) (i x : Fin d) :=
    mubFieldBasis Q (labels a) (coord i) (coord x)
  have inner (a b : Fin (d + 1)) (i j : Fin d) :
      mubLocalInner (B a i) (B b j) =
        mubLocalInner (mubFieldBasis Q (labels a) (coord i))
          (mubFieldBasis Q (labels b) (coord j)) := by
    unfold mubLocalInner B
    exact Equiv.sum_comp coord (fun x =>
      star (mubFieldBasis Q (labels a) (coord i) x) * mubFieldBasis Q (labels b) (coord j) x)
  refine ⟨B, ?_, ?_⟩
  · intro a i j
    rw [inner, hSame]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  · intro a b hab i j
    rw [inner, hDiff _ _ (fun h => hab (labels.injective h)), hcard]

theorem muProductHasBases_attains {n : ℕ} (dims : Fin n → ℕ) (smallest : Fin n)
    (minimal : ∀ r, dims smallest ≤ dims r)
    (primePowers : ∀ r, muProductPrimePower (dims r)) :
    muProductHasBases dims (dims smallest + 1) := by
  classical
  choose B hSame hDiff using (fun r : Fin n => mubPrimePower_bases (dims r) (primePowers r))
  let embed (r : Fin n) : Fin (dims smallest + 1) → Fin (dims r + 1) :=
    Fin.castLE (Nat.succ_le_succ (minimal r))
  have inj (r : Fin n) : Function.Injective (embed r) := Fin.castLE_injective _
  let localVec (b : Fin (dims smallest + 1)) (i : (r : Fin n) → Fin (dims r))
      (r : Fin n) := B r (embed r b) (i r)
  have inner (b c : Fin (dims smallest + 1)) (i j : (r : Fin n) → Fin (dims r)) :
      muProductInner (localCoordinateProduct (localVec b i))
        (localCoordinateProduct (localVec c j)) =
          ∏ r, mubLocalInner (localVec b i r) (localVec c j r) :=
    local_inner_product (localVec b i) (localVec c j)
  refine ⟨fun b i => localCoordinateProduct (localVec b i), ?_, ?_, ?_⟩
  · intro b i j
    rw [inner]
    simp only [localVec, hSame]
    by_cases h : i = j
    · subst j
      simp
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
      simp only [h, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  · intro b i
    refine ⟨localVec b i, fun r => ?_, fun _ => rfl⟩
    have h := congrArg (fun z : ℂ => z.re) (hSame r (embed r b) (i r) (i r))
    simp only [ite_true, mubLocalInner, Complex.re_sum, Complex.one_re] at h
    simpa only [localVec, mul_comm (star (_ : ℂ)), show ∀ z : ℂ,
      (z * star z).re = Complex.normSq z from fun z => by
        change (z * (starRingEnd ℂ) z).re = _
        rw [Complex.mul_conj, Complex.ofReal_re]] using h
  · intro b c hbc i j
    rw [inner, map_prod]
    simp_rw [localVec, hDiff _ _ _ (fun h => hbc (inj _ h))]
    rw [Finset.prod_inv_distrib, Nat.cast_prod, one_div]
