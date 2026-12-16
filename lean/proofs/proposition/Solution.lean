import Target
import TreeCharpoly

open Polynomial

theorem wishpool_solution : wishpool_target_prop := by
  change (treeMatrix 1).charpoly = X ^ 2 - 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (treeMatrix (n + 1)).charpoly =
        ((treeMatrix n).charpoly - X * (Finset.Ico 1 n).prod (fun k => (treeMatrix k).charpoly)) *
          ((treeMatrix n).charpoly + X * (Finset.Ico 1 n).prod (fun k => (treeMatrix k).charpoly))
  simp only [treeMatrix_charpoly]
  constructor
  · simp [recurPoly]
  · intro n hn
    rw [recurPoly, recurPoly_second n hn]
    ring
