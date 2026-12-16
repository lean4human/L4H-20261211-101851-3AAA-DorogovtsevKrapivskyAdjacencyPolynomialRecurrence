import Mathlib

open Matrix Polynomial

theorem doubled_block_det {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (p q : R) (hp : p ≠ 0) :
    (fromBlocks (p • (1 : Matrix ι ι R) - q • A) (-(q • (1 : Matrix ι ι R)))
      (-(q • (1 : Matrix ι ι R))) (p • (1 : Matrix ι ι R))).det =
        (((p ^ 2 - q ^ 2) • (1 : Matrix ι ι R)) - (p*q) • A).det := by
  let I : Matrix ι ι R := 1
  let U := fromBlocks (p • I) (q • I) 0 I
  let B := fromBlocks (p • I - q • A) (-(q • I)) (-(q • I)) (p • I)
  let K := (p ^ 2 - q ^ 2) • I - (p * q) • A
  change B.det = K.det
  have hmul : U * B = fromBlocks K 0 (-(q • I)) (p • I) := by
    simp only [U, B, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, zero_add, I,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one,
      smul_zero, zero_add, add_zero, smul_smul, K, pow_two]
    have h : q * p = p * q := mul_comm q p
    rw [h, neg_add_cancel, sub_smul]
    abel
  have hd := congrArg Matrix.det hmul
  change (U * B).det = (fromBlocks K 0 (-(q • I)) (p • I)).det at hd
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂] at hd
  have hU : U.det = p ^ Fintype.card ι := by
    simp [U, I, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
  rw [hU, show (p • I).det = p ^ Fintype.card ι by simp [I, Matrix.det_smul],
    mul_comm K.det] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ hp) hd

noncomputable def recurPoly : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (X, 1)
  | n + 1 =>
    let pair := recurPoly n
    (pair.1 ^ 2 - pair.2 ^ 2, pair.1 * pair.2)

theorem recurPoly_degrees (n : ℕ) :
    (recurPoly n).1 ≠ 0 ∧ (recurPoly n).2 ≠ 0 ∧
      (recurPoly n).1.natDegree = 2 ^ n ∧ (recurPoly n).2.natDegree = 2 ^ n - 1 := by
  induction n with
  | zero => simp [recurPoly]
  | succ n ih =>
    obtain ⟨hp, hq, hpd, hqd⟩ := ih
    have hn : 0 < 2 ^ n := by positivity
    let a := (recurPoly n).1
    let b := (recurPoly n).2
    have ha : a ≠ 0 := hp
    have hb : b ≠ 0 := hq
    have had : a.natDegree = 2 ^ n := hpd
    have hbd : b.natDegree = 2 ^ n - 1 := hqd
    have hlt : (b ^ 2).natDegree < (a ^ 2).natDegree := by
      rw [natDegree_pow, natDegree_pow, had, hbd]
      omega
    have hdeg := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [natDegree_pow, had] at hdeg
    change a ^ 2 - b ^ 2 ≠ 0 ∧ a * b ≠ 0 ∧
      (a ^ 2 - b ^ 2).natDegree = 2 ^ (n + 1) ∧
      (a * b).natDegree = 2 ^ (n + 1) - 1
    refine ⟨?_, mul_ne_zero ha hb, ?_, ?_⟩
    · intro hzero
      rw [hzero, natDegree_zero] at hdeg
      omega
    · rw [hdeg, pow_succ]
      omega
    · rw [natDegree_mul ha hb, had, hbd, pow_succ]
      omega
