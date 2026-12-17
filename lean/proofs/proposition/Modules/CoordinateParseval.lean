import Mathlib

open scoped BigOperators

def tensorCoordinateInner {α : Type*} [Fintype α] (x y : α → ℂ) : ℂ :=
  ∑ j, star (x j) * y j

theorem tensorCoordinate_parseval {α : Type*} [Fintype α] [DecidableEq α]
    (basis : α → α → ℂ)
    (orthonormal : ∀ i j, tensorCoordinateInner (basis i) (basis j) =
      if i = j then 1 else 0)
    (v : α → ℂ) :
    (∑ j, Complex.normSq (tensorCoordinateInner v (basis j))) = ∑ i, Complex.normSq (v i) := by
  let U : Matrix α α ℂ := fun i j => basis j i
  let W : Matrix Unit α ℂ := fun _ i => star (v i)
  let V : Matrix α Unit ℂ := fun i _ => v i
  have columns : U.conjTranspose * U = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact orthonormal i j
  have rows : U * U.conjTranspose = 1 := mul_eq_one_comm.mp columns
  have product : (W * U) * (U.conjTranspose * V) = W * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, rows, Matrix.one_mul]
  have leftEntry (j : α) : (W*U) () j = tensorCoordinateInner v (basis j) := rfl
  have rightEntry (j : α) : (U.conjTranspose*V) j () = star (tensorCoordinateInner v (basis j)) := by
    rw [Matrix.mul_apply]
    change (∑ i, star (basis j i) * v i) = _
    simp [tensorCoordinateInner,star_sum,star_mul]
  have evaluate := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) product
  change ((W * U) * (U.conjTranspose * V)) () () = (W * V) () () at evaluate
  rw [Matrix.mul_apply, Matrix.mul_apply] at evaluate
  simp only [leftEntry,rightEntry,Complex.star_def,Complex.mul_conj] at evaluate
  have rightDiag (i : α) : W () i * V i () = (Complex.normSq (v i) : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  simp_rw [rightDiag] at evaluate
  exact_mod_cast evaluate
