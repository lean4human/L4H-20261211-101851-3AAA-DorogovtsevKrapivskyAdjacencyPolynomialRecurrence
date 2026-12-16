import BlockRecurrence
import TreeBlocks

open Matrix Polynomial

noncomputable def treePencil (n : ℕ) (p q : Polynomial ℤ) :=
  p • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ)) -
    q • (treeMatrix n).map (Polynomial.C : ℤ →+* Polynomial ℤ)

theorem treePencil_blocks (n : ℕ) (p q : Polynomial ℤ) :
    (treePencil (n + 1) p q).submatrix (treeLayers n) (treeLayers n) =
      fromBlocks (treePencil n p q)
        (-(q • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ))))
        (-(q • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ))))
        (p • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (Polynomial ℤ))) := by
  have hmap :
      ((treeMatrix (n + 1)).map (Polynomial.C : ℤ →+* Polynomial ℤ)).submatrix
        (treeLayers n) (treeLayers n) =
        fromBlocks ((treeMatrix n).map (Polynomial.C : ℤ →+* Polynomial ℤ)) 1 1 0 := by
    change (((treeMatrix (n + 1)).submatrix (treeLayers n) (treeLayers n)).map
        (Polynomial.C : ℤ →+* Polynomial ℤ)) = _
    rw [treeMatrix_blocks, fromBlocks_map]
    simp
  have hone : ((1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (Polynomial ℤ))).submatrix
      (treeLayers n) (treeLayers n) = fromBlocks 1 0 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, (treeLayers n).injective.eq_iff]
  change p • ((1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (Polynomial ℤ))).submatrix
      (treeLayers n) (treeLayers n) -
    q • ((treeMatrix (n + 1)).map (Polynomial.C : ℤ →+* Polynomial ℤ)).submatrix
      (treeLayers n) (treeLayers n) = _
  rw [hone, hmap]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [treePencil, Matrix.smul_apply, Matrix.one_apply]

theorem treePencil_det_succ (n : ℕ) (p q : Polynomial ℤ) (hp : p ≠ 0) :
    (treePencil (n + 1) p q).det = (treePencil n (p ^ 2 - q ^ 2) (p * q)).det := by
  rw [← Matrix.det_submatrix_equiv_self (treeLayers n), treePencil_blocks]
  exact doubled_block_det ((treeMatrix n).map (Polynomial.C : ℤ →+* Polynomial ℤ)) p q hp

theorem treePencil_iterates (n j : ℕ) :
    (treePencil n (recurPoly j).1 (recurPoly j).2).det = (recurPoly (n + j)).1 := by
  induction n generalizing j with
  | zero =>
    change (treePencil 0 (recurPoly j).1 (recurPoly j).2).det = _
    have hzero : treeMatrix 0 = 0 := by ext i k; rfl
    simp [treePencil, hzero]
  | succ n ih =>
    rw [treePencil_det_succ n _ _ (recurPoly_degrees j).1]
    change (treePencil n (recurPoly (j + 1)).1 (recurPoly (j + 1)).2).det = _
    rw [ih, show n + (j + 1) = n + 1 + j by omega]

theorem treeMatrix_charpoly (n : ℕ) : (treeMatrix n).charpoly = (recurPoly n).1 := by
  have h := treePencil_iterates n 0
  rw [Nat.add_zero] at h
  change (treePencil n X 1).det = _ at h
  unfold Matrix.charpoly
  convert h using 1
  unfold Matrix.charmatrix treePencil
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem recurPoly_second (n : ℕ) (hn : 1 ≤ n) :
    (recurPoly n).2 = X * (Finset.Ico 1 n).prod (fun i => (recurPoly i).1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [recurPoly]
  | succ n hn ih =>
    rw [recurPoly, Finset.prod_Ico_succ_top hn, ih]
    ring
