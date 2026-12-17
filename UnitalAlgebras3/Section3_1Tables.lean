import UnitalAlgebras3.Section3_1

/-!
# Section 3.1: the three tables of varieties

Each table of the paper is transcribed as a function `MainAlg → Row`, one line per line of the
printed table. The entry `yes` is `True`, `no` is `False`, and `iff P` is the proposition `P` in the
parameters of the family. The theorem `table?_correct` says that every entry of the table is right,
for all values of the parameters.
-/

noncomputable section

set_option maxHeartbeats 2000000

namespace UnitalAlgebras3

/-- The four entries of a line of a table. -/
structure Row where
  /-- first column -/
  c1 : Prop
  /-- second column -/
  c2 : Prop
  /-- third column -/
  c3 : Prop
  /-- fourth column -/
  c4 : Prop

/-- The entry `yes`. -/
abbrev yes : Prop := True

/-- The entry `no`. -/
abbrev no : Prop := False

/-- The footnote `(*)`: `α = 0`, `β = ±1`. -/
def star1 (α β : ℂ) : Prop := α = 0 ∧ (β = 1 ∨ β = -1)

/-- The footnote `(**)`: `(α,β,ξ₁,ξ₂,ξ₃) = (0,0,0,±1,0)`. -/
def star2 (α β ξ₁ ξ₂ ξ₃ : ℂ) : Prop :=
  α = 0 ∧ β = 0 ∧ ξ₁ = 0 ∧ (ξ₂ = 1 ∨ ξ₂ = -1) ∧ ξ₃ = 0

/-- The footnote `(***)`: `(α,β,γ,ξ₁,ξ₂,ξ₃) = (0,1,0,0,0,0)`. -/
def star3 (α β γ ξ₁ ξ₂ ξ₃ : ℂ) : Prop :=
  α = 0 ∧ β = 1 ∧ γ = 0 ∧ ξ₁ = 0 ∧ ξ₂ = 0 ∧ ξ₃ = 0

/-- The footnote `(****)`: `(α,β,γ) = (0,1,0)`. -/
def star4 (α β γ : ℂ) : Prop := α = 0 ∧ β = 1 ∧ γ = 0

/-- The footnote `ξ = 0`: `ξ₁ = ξ₂ = ξ₃ = 0`. -/
def xiZero (ξ₁ ξ₂ ξ₃ : ℂ) : Prop := ξ₁ = 0 ∧ ξ₂ = 0 ∧ ξ₃ = 0

/-! ## Table 1 -/

/-- The entry "Cor. 16", left-symmetric column, line `A₂₃`: the algebra is associative (`(***)`) or
isomorphic to the algebra of type `A₂₃` in the list of Corollary 16 (B). -/
def cor16LS (α β γ ξ₁ ξ₂ ξ₃ : ℂ) : Prop :=
  star3 α β γ ξ₁ ξ₂ ξ₃ ∨ Isomorphic (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult
    (MainAlg.a23 (45 / 16) (25 / 16) (45 / 16) 0 (-3 / 4) (3 / 4)).mult

/-- The entry "Cor. 16", antiflexible column, line `A₂₃`: the algebra is associative (`(***)`) or
isomorphic to an algebra of type `A₂₃` in the list of Corollary 16 (C). -/
def cor16AF (α β γ ξ₁ ξ₂ ξ₃ : ℂ) : Prop :=
  star3 α β γ ξ₁ ξ₂ ξ₃ ∨
    (∃ η : ℂ, η ≠ 0 ∧ Isomorphic (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult
      (MainAlg.a23 0 1 0 η 0 0).mult) ∨
    (∃ t : ℂ, t ≠ 0 ∧ Isomorphic (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult
      (MainAlg.a23 (t ^ 2) (1 - t ^ 2) (t ^ 2) t t t).mult)

/-- **Table 1**: associative ⊂ assosymmetric ⊂ left-symmetric, antiflexible.
Columns: associative, assosymmetric, left-symmetric, antiflexible. -/
def table1 : MainAlg → Row
  | .a01 => ⟨yes, yes, yes, yes⟩
  | .a02 => ⟨no, no, no, yes⟩
  | .a03 => ⟨no, no, no, no⟩
  | .a04 => ⟨no, no, no, no⟩
  | .a05 α => ⟨α ^ 2 = 1, α ^ 2 = 1, α ^ 2 = 1, α ^ 2 = 1⟩
  | .a06 _ => ⟨no, no, no, no⟩
  | .a07 _ => ⟨no, no, no, no⟩
  | .a08 _ => ⟨no, no, no, no⟩
  | .a09 _ _ => ⟨no, no, no, no⟩
  | .a10 => ⟨yes, yes, yes, yes⟩
  | .a11 => ⟨no, no, no, yes⟩
  | .a12 _ => ⟨no, no, no, no⟩
  | .a13 _ => ⟨no, no, no, no⟩
  | .a14 _ _ _ => ⟨no, no, no, no⟩
  | .a15 α β => ⟨no, star1 α β, star1 α β, star1 α β⟩
  | .a16 _ _ _ => ⟨no, no, no, no⟩
  | .a17 _ _ _ _ => ⟨no, no, no, no⟩
  | .a18 α β γ => ⟨no, no, no, α = 0 ∧ β = 0 ∧ γ = 0⟩
  | .a19 _ _ => ⟨no, no, no, no⟩
  | .a20 α β => ⟨α = 0 ∧ β = 0, α = 0 ∧ β = 0, α = β ^ 2 + β, α = β ^ 2⟩
  | .a21 _ _ _ _ => ⟨no, no, no, no⟩
  | .a22 α β ξ₁ ξ₂ ξ₃ => ⟨no, no, no, star2 α β ξ₁ ξ₂ ξ₃⟩
  | .a23 α β γ ξ₁ ξ₂ ξ₃ => ⟨star3 α β γ ξ₁ ξ₂ ξ₃, star3 α β γ ξ₁ ξ₂ ξ₃,
      cor16LS α β γ ξ₁ ξ₂ ξ₃, cor16AF α β γ ξ₁ ξ₂ ξ₃⟩

/-- Column "associative" (it is the first column of all three tables). -/
theorem table1_associative (X : MainAlg) : IsAssociative X.mult ↔ (table1 X).c1 := by
  rw [X.isAssociative_iff']
  cases X <;> simp [assocCond, MainAlg.alg, MainAlg.xi, table1, star3]

theorem table1_assosymmetric (X : MainAlg) : IsAssosymmetric X.mult ↔ (table1 X).c2 := by
  rw [X.mult_def, isAssosymmetric_iff]
  cases X <;> simp [assosymCond, assocCond, MainAlg.alg, MainAlg.xi, table1, star1, star3]

theorem cor16LS_iff (α β γ ξ₁ ξ₂ ξ₃ : ℂ) :
    IsLeftSymmetric (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult ↔ cor16LS α β γ ξ₁ ξ₂ ξ₃ := by
  have ha := table1_associative (.a23 α β γ ξ₁ ξ₂ ξ₃)
  have hB := corollary16_B (.a23 α β γ ξ₁ ξ₂ ξ₃)
  simp only [table1] at ha
  constructor
  · intro h
    by_cases hs : IsAssociative (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult
    · exact Or.inl (ha.1 hs)
    · rcases hB.1 ⟨h, hs⟩ with h | ⟨b, -, h⟩ | h
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact Or.inr h
  · rintro (h | h)
    · exact (ha.2 h).isAssosymmetric.isLeftSymmetric
    · exact (hB.2 (Or.inr (Or.inr h))).1

theorem cor16AF_iff (α β γ ξ₁ ξ₂ ξ₃ : ℂ) :
    IsAntiflexible (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult ↔ cor16AF α β γ ξ₁ ξ₂ ξ₃ := by
  have ha := table1_associative (.a23 α β γ ξ₁ ξ₂ ξ₃)
  have hC := corollary16_C (.a23 α β γ ξ₁ ξ₂ ξ₃)
  simp only [table1] at ha
  constructor
  · intro h
    by_cases hs : IsAssociative (MainAlg.a23 α β γ ξ₁ ξ₂ ξ₃).mult
    · exact Or.inl (ha.1 hs)
    · rcases hC.1 ⟨h, hs⟩ with h | h | h | h | ⟨b, -, h⟩ | h | h | h
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact ((mainTheorem_isomorphic_iff _ _).1 h).elim
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact (ha.2 h).isAssosymmetric.isAntiflexible
    · exact (hC.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))).1
    · exact (hC.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))).1

theorem table1_leftSymmetric (X : MainAlg) : IsLeftSymmetric X.mult ↔ (table1 X).c3 := by
  by_cases h23 : ∃ α β γ ξ₁ ξ₂ ξ₃, X = .a23 α β γ ξ₁ ξ₂ ξ₃
  · obtain ⟨α, β, γ, ξ₁, ξ₂, ξ₃, rfl⟩ := h23
    exact cor16LS_iff α β γ ξ₁ ξ₂ ξ₃
  · rw [X.mult_def, isLeftSymmetric_iff]
    cases X <;> simp [lsCond, MainAlg.alg, MainAlg.xi, table1, star1] at h23 ⊢

theorem table1_antiflexible (X : MainAlg) : IsAntiflexible X.mult ↔ (table1 X).c4 := by
  by_cases h23 : ∃ α β γ ξ₁ ξ₂ ξ₃, X = .a23 α β γ ξ₁ ξ₂ ξ₃
  · obtain ⟨α, β, γ, ξ₁, ξ₂, ξ₃, rfl⟩ := h23
    exact cor16AF_iff α β γ ξ₁ ξ₂ ξ₃
  · rw [X.mult_def, isAntiflexible_iff]
    cases X <;> simp [afCond, MainAlg.alg, MainAlg.xi, table1, star1, star2] at h23 ⊢ <;> grind

/-- **Table 1 is correct**: every entry of every line, for all values of the parameters. -/
theorem table1_correct (X : MainAlg) :
    (IsAssociative X.mult ↔ (table1 X).c1) ∧ (IsAssosymmetric X.mult ↔ (table1 X).c2) ∧
      (IsLeftSymmetric X.mult ↔ (table1 X).c3) ∧ (IsAntiflexible X.mult ↔ (table1 X).c4) :=
  ⟨table1_associative X, table1_assosymmetric X, table1_leftSymmetric X, table1_antiflexible X⟩

/-! ## Table 2 -/

/-- **Table 2**: associative ⊂ noncommutative Jordan ⊂ flexible ⊂ third-power-associative.
Columns: associative, noncommutative Jordan, flexible, third-power-associative. -/
def table2 : MainAlg → Row
  | .a01 => ⟨yes, yes, yes, yes⟩
  | .a02 => ⟨no, no, no, yes⟩
  | .a03 => ⟨no, yes, yes, yes⟩
  | .a04 => ⟨no, no, no, yes⟩
  | .a05 α => ⟨α ^ 2 = 1, yes, yes, yes⟩
  | .a06 _ => ⟨no, no, no, yes⟩
  | .a07 _ => ⟨no, no, no, yes⟩
  | .a08 _ => ⟨no, no, no, yes⟩
  | .a09 α β => ⟨no, α = 0 ∧ β = 0, α = 0 ∧ β = 0, yes⟩
  | .a10 => ⟨yes, yes, yes, yes⟩
  | .a11 => ⟨no, no, no, no⟩
  | .a12 _ => ⟨no, no, no, no⟩
  | .a13 _ => ⟨no, no, no, no⟩
  | .a14 _ _ _ => ⟨no, no, no, no⟩
  | .a15 α β => ⟨no, no, α = 0 ∧ β = 0, α = 0 ∧ β = 0⟩
  | .a16 ξ₁ ξ₂ ξ₃ => ⟨no, no, xiZero ξ₁ ξ₂ ξ₃, xiZero ξ₁ ξ₂ ξ₃⟩
  | .a17 _ ξ₁ ξ₂ ξ₃ => ⟨no, no, xiZero ξ₁ ξ₂ ξ₃, xiZero ξ₁ ξ₂ ξ₃⟩
  | .a18 _ _ _ => ⟨no, no, no, no⟩
  | .a19 _ _ => ⟨no, no, no, no⟩
  | .a20 α β => ⟨α = 0 ∧ β = 0, α = 0 ∧ β = 0, β = 0, β = 0⟩
  | .a21 _ ξ₁ ξ₂ ξ₃ => ⟨no, no, xiZero ξ₁ ξ₂ ξ₃, xiZero ξ₁ ξ₂ ξ₃⟩
  | .a22 _ _ ξ₁ ξ₂ ξ₃ => ⟨no, no, xiZero ξ₁ ξ₂ ξ₃, xiZero ξ₁ ξ₂ ξ₃⟩
  | .a23 α β γ ξ₁ ξ₂ ξ₃ => ⟨star3 α β γ ξ₁ ξ₂ ξ₃, star3 α β γ ξ₁ ξ₂ ξ₃,
      xiZero ξ₁ ξ₂ ξ₃, xiZero ξ₁ ξ₂ ξ₃⟩

theorem table2_associative (X : MainAlg) : IsAssociative X.mult ↔ (table2 X).c1 := by
  rw [table1_associative]
  cases X <;> rfl

theorem table2_noncommJordan (X : MainAlg) : IsNoncommJordan X.mult ↔ (table2 X).c2 := by
  rw [corollary17_B_list]
  cases X <;> simp [table2, star3]

theorem table2_flexible (X : MainAlg) : IsFlexible X.mult ↔ (table2 X).c3 := by
  rw [X.isFlexible_iff']
  cases X <;> simp [MainAlg.xi, table2, xiZero]
  case a14 hβ => exact fun _ => hβ

theorem table2_thirdPowerAssociative (X : MainAlg) :
    IsThirdPowerAssociative X.mult ↔ (table2 X).c4 := by
  rw [X.mult_def, corollary18_A]
  cases X <;> simp [MainAlg.alg, MainAlg.xi, Thm5Alg.kernelType, table2, xiZero]
  case a14 hβ => exact fun _ => hβ

/-- **Table 2 is correct**: every entry of every line, for all values of the parameters. -/
theorem table2_correct (X : MainAlg) :
    (IsAssociative X.mult ↔ (table2 X).c1) ∧ (IsNoncommJordan X.mult ↔ (table2 X).c2) ∧
      (IsFlexible X.mult ↔ (table2 X).c3) ∧ (IsThirdPowerAssociative X.mult ↔ (table2 X).c4) :=
  ⟨table2_associative X, table2_noncommJordan X, table2_flexible X,
    table2_thirdPowerAssociative X⟩

/-! ## Table 3 -/

/-- **Table 3**: associative ⊂ noncommutative Jordan ⊂ power-associative ⊂ Jordan-admissible.
Columns: associative, noncommutative Jordan, power-associative, Jordan-admissible. -/
def table3 : MainAlg → Row
  | .a01 => ⟨yes, yes, yes, yes⟩
  | .a02 => ⟨no, no, yes, yes⟩
  | .a03 => ⟨no, yes, yes, yes⟩
  | .a04 => ⟨no, no, yes, yes⟩
  | .a05 α => ⟨α ^ 2 = 1, yes, yes, yes⟩
  | .a06 _ => ⟨no, no, yes, yes⟩
  | .a07 _ => ⟨no, no, yes, yes⟩
  | .a08 _ => ⟨no, no, yes, yes⟩
  | .a09 α β => ⟨no, α = 0 ∧ β = 0, yes, yes⟩
  | .a10 => ⟨yes, yes, yes, yes⟩
  | .a11 => ⟨no, no, no, yes⟩
  | .a12 _ => ⟨no, no, no, yes⟩
  | .a13 _ => ⟨no, no, no, yes⟩
  | .a14 _ _ _ => ⟨no, no, no, no⟩
  | .a15 _ _ => ⟨no, no, no, no⟩
  | .a16 _ _ _ => ⟨no, no, no, no⟩
  | .a17 _ _ _ _ => ⟨no, no, no, no⟩
  | .a18 α _ _ => ⟨no, no, no, α = 0⟩
  | .a19 α _ => ⟨no, no, no, α = 0⟩
  | .a20 α β => ⟨α = 0 ∧ β = 0, α = 0 ∧ β = 0, α = 0 ∧ β = 0, α = 0⟩
  | .a21 _ _ _ _ => ⟨no, no, no, no⟩
  | .a22 _ _ _ _ _ => ⟨no, no, no, no⟩
  | .a23 α β γ ξ₁ ξ₂ ξ₃ => ⟨star3 α β γ ξ₁ ξ₂ ξ₃, star3 α β γ ξ₁ ξ₂ ξ₃,
      star3 α β γ ξ₁ ξ₂ ξ₃, star4 α β γ⟩

theorem table3_associative (X : MainAlg) : IsAssociative X.mult ↔ (table3 X).c1 := by
  rw [table1_associative]
  cases X <;> rfl

theorem table3_noncommJordan (X : MainAlg) : IsNoncommJordan X.mult ↔ (table3 X).c2 := by
  rw [table2_noncommJordan]
  cases X <;> rfl

theorem table3_powerAssociative (X : MainAlg) :
    IsPowerAssociative X.mult ↔ (table3 X).c3 := by
  rw [X.mult_def, corollary18_B, isJordan_iff]
  cases X <;> simp [JordanList, MainAlg.alg, MainAlg.xi, Thm5Alg.kernelType, table3, star3] <;>
    tauto

theorem table3_jordanAdmissible (X : MainAlg) :
    IsJordanAdmissible X.mult ↔ (table3 X).c4 := by
  rw [X.mult_def, corollary18_C]
  cases X <;> simp [JordanList, MainAlg.alg, table3, star4]

/-- **Table 3 is correct**: every entry of every line, for all values of the parameters. -/
theorem table3_correct (X : MainAlg) :
    (IsAssociative X.mult ↔ (table3 X).c1) ∧ (IsNoncommJordan X.mult ↔ (table3 X).c2) ∧
      (IsPowerAssociative X.mult ↔ (table3 X).c3) ∧ (IsJordanAdmissible X.mult ↔ (table3 X).c4) :=
  ⟨table3_associative X, table3_noncommJordan X, table3_powerAssociative X,
    table3_jordanAdmissible X⟩

end UnitalAlgebras3