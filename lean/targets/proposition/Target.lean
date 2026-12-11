import Mathlib

def wishpool_target_prop : Prop :=
  let adjacency : ℕ → ℕ → ℕ → ℤ :=
    fun n =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℤ)
        (fun _ _ => 0)
        (fun k previous u v =>
          if u < 2 ^ k ∧ v < 2 ^ k then previous u v
          else if (u < 2 ^ k ∧ v = 2 ^ k + u) ∨
              (v < 2 ^ k ∧ u = 2 ^ k + v) then 1
          else 0)
        n
  let A : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ :=
    fun n i j => adjacency n i.val j.val
  let U : ℕ → Polynomial ℤ := fun n => Matrix.charpoly (A n)
  U 1 = Polynomial.X ^ 2 - 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      let P := (Finset.Ico 1 n).prod U
      U (n + 1) = (U n - Polynomial.X * P) * (U n + Polynomial.X * P)
