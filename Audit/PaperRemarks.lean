import UnitalAlgebras3

/-!
Evidence for the remarks on the text of the paper (see `report/formalization_report.pdf`).

Run: `lake env lean Audit/PaperRemarks.lean`
-/

namespace UnitalAlgebras3

/-- Remark 1. Without `β ≠ 0` the family `A₁₄^{α,β} = 𝒜₀₅[(α,β,0)]` contains `A₁₅^{α,0}`. -/
theorem remark_A14 (α : ℂ) : withXi E A05 ![α, 0, 0] = (MainAlg.a15 α 0).mult :=
  mainTheorem_A14_zero α

/-- Remark 1, consequence for the second table of 3.1. `𝒜₀₅[(0,0,0)]` (which would be `A₁₄^{0,0}`) is
flexible and third-power-associative, although the row `A₁₄` of the table says "no", "no". -/
theorem remark_A14_table :
    IsFlexible (withXi E A05 ![0, 0, 0]) ∧ IsThirdPowerAssociative (withXi E A05 ![0, 0, 0]) := by
  have h0 : (![0, 0, 0] : Fin 3 → ℂ) = 0 := by ext i; fin_cases i <;> rfl
  have hc : IsCommutative A05 := commTable_isCommutative _ _ _
  have h : IsFlexible (withXi E A05 ![0, 0, 0]) := by
    rw [h0, withXi_zero (A := A05) hc]
    exact hc.isFlexible
  exact ⟨h, h.isThirdPowerAssociative⟩

/-- Remark 2. `A₁₅^{0,-1}` is in the list of the Main Theorem, is left-symmetric, antiflexible and
not associative, and it is not the algebra `A₁₅^{0,1}` (it is only isomorphic to it). -/
theorem remark_A15 :
    IsLeftSymmetric (MainAlg.a15 0 (-1)).mult ∧ IsAntiflexible (MainAlg.a15 0 (-1)).mult ∧
      ¬ IsAssociative (MainAlg.a15 0 (-1)).mult ∧
      (MainAlg.a15 0 (-1)).mult ≠ (MainAlg.a15 0 1).mult ∧
      Isomorphic (MainAlg.a15 0 (-1)).mult (MainAlg.a15 0 1).mult := by
  have h : Isomorphic (MainAlg.a15 0 (-1)).mult (MainAlg.a15 0 1).mult :=
    (mainTheorem_isomorphic_iff _ _).2 (by simp [MainAlg.Rel])
  have hB := (corollary16_B (.a15 0 (-1))).2 (Or.inl h)
  have hC := (corollary16_C (.a15 0 (-1))).2 (Or.inr (Or.inr (Or.inl h)))
  refine ⟨hB.1, hC.1, hB.2, fun he => ?_, h⟩
  have h1 := congrFun (LinearMap.congr_fun₂ he (E 1) (E 2)) 2
  rw [MainAlg.mult_eq_tbl, MainAlg.mult_eq_tbl] at h1
  simp [MainAlg.tbl, unitTable_apply] at h1
  norm_num at h1

/-- Remark 2. The same for `A₂₂^{0,0,0,-1,0}` and the antiflexible identity. -/
theorem remark_A22 :
    IsAntiflexible (MainAlg.a22 0 0 0 (-1) 0).mult ∧
      ¬ IsAssociative (MainAlg.a22 0 0 0 (-1) 0).mult ∧
      (MainAlg.a22 0 0 0 (-1) 0).mult ≠ (MainAlg.a22 0 0 0 1 0).mult := by
  have h : Isomorphic (MainAlg.a22 0 0 0 (-1) 0).mult (MainAlg.a22 0 0 0 1 0).mult :=
    (mainTheorem_isomorphic_iff _ _).2 (by simp [MainAlg.Rel])
  have hC := (corollary16_C (.a22 0 0 0 (-1) 0)).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  refine ⟨hC.1, hC.2, fun he => ?_⟩
  have h1 := congrFun (LinearMap.congr_fun₂ he (E 1) (E 2)) 1
  rw [MainAlg.mult_eq_tbl, MainAlg.mult_eq_tbl] at h1
  simp [MainAlg.tbl, unitTable_apply] at h1
  norm_num at h1

/-- Remark 3. `A₂₃^{0,1,0,0,0,0}` is associative, hence left-symmetric and antiflexible, although
the lists of Corollary 16 (B), (C) contain only non-associative algebras. -/
theorem remark_A23 :
    IsAssociative (MainAlg.a23 0 1 0 0 0 0).mult ∧
      IsLeftSymmetric (MainAlg.a23 0 1 0 0 0 0).mult ∧
      IsAntiflexible (MainAlg.a23 0 1 0 0 0 0).mult := by
  have h : IsAssociative (MainAlg.a23 0 1 0 0 0 0).mult :=
    (corollary15_list _).2 (Or.inr (Or.inr (Or.inr (Or.inl (Isomorphic.refl _)))))
  exact ⟨h, h.isAssosymmetric.isLeftSymmetric, h.isAssosymmetric.isAntiflexible⟩

end UnitalAlgebras3

#print axioms UnitalAlgebras3.remark_A14
#print axioms UnitalAlgebras3.remark_A14_table
#print axioms UnitalAlgebras3.remark_A15
#print axioms UnitalAlgebras3.remark_A22
#print axioms UnitalAlgebras3.remark_A23
