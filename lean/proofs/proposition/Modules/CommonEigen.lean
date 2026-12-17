import Mathlib

open Module.End

/-- A commuting finite family over an algebraically closed field has a common eigenvector
in each of its nonzero invariant subspaces. -/
theorem mubCommonEigenvector {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : I → V →ₗ[ℂ] V)
    (comm : ∀ i j, Commute (T i) (T j))
    (s : Finset I) (U : Submodule ℂ V) (hU : U ≠ ⊥)
    (inv : ∀ i, Set.MapsTo (T i) U U) :
    ∃ v ∈ U, v ≠ 0 ∧ ∀ i ∈ s, ∃ a : ℂ, T i v = a • v := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact ⟨v, hv, hne, by simp⟩
  | @insert i s hi ih =>
    let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    let R : U →ₗ[ℂ] U := (T i).restrict (inv i)
    obtain ⟨a, ha⟩ := exists_eigenvalue R
    obtain ⟨u, hu⟩ := ha.exists_hasEigenvector
    let W := U ⊓ eigenspace (T i) a
    have hfixed (x : U) (hx : x ∈ eigenspace R a) :
        T i (x : V) = a • (x : V) :=
      congrArg (fun y : U => (y : V)) (mem_eigenspace_iff.mp hx)
    have hW : W ≠ ⊥ := by
      intro h
      have huw : (u : V) ∈ W := ⟨u.property, mem_eigenspace_iff.mpr (hfixed u hu.1)⟩
      rw [h, Submodule.mem_bot] at huw
      exact hu.2 (Subtype.ext huw)
    have hinv j : Set.MapsTo (T j) W W := by
      intro x hx
      have hx' : x ∈ U ∧ x ∈ eigenspace (T i) a := hx
      refine ⟨inv j hx'.1, mem_eigenspace_iff.mpr ?_⟩
      have hc : T i (T j x) = T j (T i x) :=
        DFunLike.congr_fun (comm i j).eq x
      rw [hc, mem_eigenspace_iff.mp hx'.2, map_smul]
    obtain ⟨v, hv, hn, he⟩ := ih W hW hinv
    refine ⟨v, hv.1, hn, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨a, mem_eigenspace_iff.mp hv.2⟩
    · exact he j hj
