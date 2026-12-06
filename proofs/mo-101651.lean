import OMAStatements.S_mo_101651

/-! Credit: @allgrit
Решение задачи Федерико Полони. Формулировка: @marcusbuffett, PR #157762.
Критерий следует из правила Крамера и положительности квадрата определителя. -/

open Matrix

namespace MO101651Proof

theorem nonnegative_solution_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ι → ℝ) (hA : A.det ≠ 0) :
    (∃ x, A *ᵥ x = c ∧ ∀ j, 0 ≤ x j) ↔ ∀ j, 0 ≤ A.det * (A.updateCol j c).det := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let y := A⁻¹ *ᵥ c
  have hy : A *ᵥ y = c := by
    simp [y, mulVec_mulVec, A.mul_nonsing_inv hu]
  have hc (j : ι) : (A.updateCol j c).det = A.det * y j := by
    exact (congrFun (A.det_smul_inv_mulVec_eq_cramer c hu) j).symm
  have he (j : ι) : 0 ≤ A.det * (A.updateCol j c).det ↔ 0 ≤ y j := by
    rw [hc, ← mul_assoc, ← sq]
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hA))
  constructor
  · rintro ⟨x, hx, hp⟩ j
    have hxy : x = y := mulVec_injective_iff_isUnit.mpr
      (A.isUnit_iff_isUnit_det.mpr hu) (hx.trans hy.symm)
    exact (he j).mpr (hxy ▸ hp j)
  · intro h
    exact ⟨y, hy, fun j => (he j).mp (h j)⟩

end MO101651Proof

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  exact MO101651Proof.nonnegative_solution_iff A c hA
