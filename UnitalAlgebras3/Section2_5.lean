import UnitalAlgebras3.Section2_4

/-!
# Section 2.5 of *Classification of 3-dimensional unital algebras*: the Main Theorem

Formalization of **Theorem 11** (Main Theorem) and of Remarks 12 and 13 of the paper by
M. Eraliyeva and I. Kaygorodov.

* `MainAlg`: the list `A₀₁, …, A₂₃` of the Main Theorem; `MainAlg.mult X = 𝒜[ξ]` (second column),
  `MainAlg.tbl X` the multiplication table of the third column, `MainAlg.mult_eq_tbl`.
* `mainTheorem_existence`: every 3-dimensional unital algebra is isomorphic to an algebra of the
  list (uses the cited existence part of Theorem 5, the hypothesis `Theorem5Existence`, proved in
  `Theorem5Exist.lean`).
* `mainTheorem_isomorphic_iff`: two algebras of the list are isomorphic iff they coincide or are
  related by an identification of the table (`MainAlg.Rel`); proved, no cited result.
* Remark 12: `remark12_multEquiv`, `remark12_finrank_mult`, `remark12_mapEquiv`,
  `remark12_finrank_maps`.
* Remark 13: `mu_unitization`, `D4sharp`, `remark13_iso`, `remark13_type`, `remark13_pairwise`,
  `remark13_symm`, `remark13_bracket`, `remark13_half`.
-/

noncomputable section

namespace UnitalAlgebras3

open Module

/-! ## Unital multiplication tables -/

/-- The multiplication with unit `e₁` and `e₂e₂ = t22`, `e₂e₃ = t23`, `e₃e₂ = t32`, `e₃e₃ = t33`. -/
def unitTable (t22 t23 t32 t33 : Fin 3 → ℂ) : Mult (Fin 3 → ℂ) :=
  ofTable E ![![E 0, E 1, E 2], ![E 1, t22, t23], ![E 2, t32, t33]]

theorem unitTable_isUnitOf (t22 t23 t32 t33 : Fin 3 → ℂ) :
    IsUnitOf (unitTable t22 t23 t32 t33) (E 0) := by
  intro x
  rw [expand E (unitTable t22 t23 t32 t33) (E 0) x, expand E (unitTable t22 t23 t32 t33) x (E 0)]
  simp only [unitTable, ofTable_basis, Fin.sum_univ_three, Basis.repr_self, Finsupp.single_apply]
  constructor <;> (conv_rhs => rw [← E.sum_repr x]) <;> simp [Fin.sum_univ_three]

theorem unitTable_apply (t22 t23 t32 t33 x y : Fin 3 → ℂ) :
    unitTable t22 t23 t32 t33 x y = (x 0 * y 0) • E 0 + (x 0 * y 1 + x 1 * y 0) • E 1 +
      (x 0 * y 2 + x 2 * y 0) • E 2 + (x 1 * y 1) • t22 + (x 1 * y 2) • t23 +
      (x 2 * y 1) • t32 + (x 2 * y 2) • t33 := by
  rw [expand E _ x y]
  simp only [Fin.sum_univ_three, unitTable, ofTable_basis]
  ext k; fin_cases k <;> simp <;> ring

/-- A linear map is multiplicative iff it is multiplicative on the basis. -/
theorem isMultiplicative_of_basis {m m' : Mult (Fin 3 → ℂ)}
    {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)} (h : ∀ i j, g (m (E i) (E j)) = m' (g (E i)) (g (E j))) :
    IsMultiplicative m m' g := by
  have : m.compr₂ g = m'.compl₁₂ g g :=
    LinearMap.ext_basis E E fun i j => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]; exact h i j
  intro x y
  exact LinearMap.congr_fun₂ this x y

/-- `𝒜[ξ]` for `𝒜 = commTable t22 t23 t33`: `e₂e₃ = t23 + ξ`, `e₃e₂ = t23 - ξ`. -/
theorem withXi_commTable (t22 t23 t33 ξ : Fin 3 → ℂ) :
    withXi E (commTable t22 t23 t33) ξ = unitTable t22 (t23 + ξ) (t23 - ξ) t33 := by
  refine LinearMap.ext_basis E E fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide only [Fin.isValue, withXi, commTable, unitTable, ofTable_basis] <;> simp

/-! ## The list of the Main Theorem -/

/-- The algebras `A₀₁, …, A₂₃` of the Main Theorem (`a14` with `β ≠ 0`, see Proposition 8). -/
inductive MainAlg
  | a01
  | a02
  | a03
  | a04
  | a05 (α : ℂ)
  | a06 (α : ℂ)
  | a07 (α : ℂ)
  | a08 (α : ℂ)
  | a09 (α β : ℂ)
  | a10
  | a11
  | a12 (α : ℂ)
  | a13 (α : ℂ)
  | a14 (α β : ℂ) (hβ : β ≠ 0)
  | a15 (α β : ℂ)
  | a16 (ξ₁ ξ₂ ξ₃ : ℂ)
  | a17 (α ξ₁ ξ₂ ξ₃ : ℂ)
  | a18 (α β γ : ℂ)
  | a19 (α β : ℂ)
  | a20 (α β : ℂ)
  | a21 (α ξ₁ ξ₂ ξ₃ : ℂ)
  | a22 (α β ξ₁ ξ₂ ξ₃ : ℂ)
  | a23 (α β γ ξ₁ ξ₂ ξ₃ : ℂ)

namespace MainAlg

/-- The commutative algebra `𝒜` of the second column. -/
def alg : MainAlg → Thm5Alg
  | a01 => .a01
  | a02 => .a01
  | a03 => .a01
  | a04 => .a01
  | a05 _ => .a02
  | a06 _ => .a02
  | a07 _ => .a02
  | a08 _ => .a03
  | a09 _ _ => .a03
  | a10 => .a04
  | a11 => .a04
  | a12 _ => .a04
  | a13 _ => .a04
  | a14 _ _ _ => .a05
  | a15 _ _ => .a05
  | a16 _ _ _ => .a06
  | a17 α _ _ _ => .a07 α
  | a18 α _ _ => .a08 α
  | a19 α _ => .a08 α
  | a20 α _ => .a08 α
  | a21 α _ _ _ => .a09 α
  | a22 α β _ _ _ => .a10 α β
  | a23 α β γ _ _ _ => .a11 α β γ

/-- The vector `ξ` of the second column. -/
def xi : MainAlg → Fin 3 → ℂ
  | a01 => ![0, 0, 0]
  | a02 => ![1, 0, 0]
  | a03 => ![0, 1, 0]
  | a04 => ![1, 1, 0]
  | a05 α => ![0, α, 0]
  | a06 α => ![1, α, 0]
  | a07 α => ![α, 0, 1]
  | a08 α => ![α, 1, 0]
  | a09 α β => ![α, 0, β]
  | a10 => ![0, 0, 0]
  | a11 => ![1, 0, 0]
  | a12 α => ![α, 0, 1]
  | a13 α => ![α, 1, 0]
  | a14 α β _ => ![α, β, 0]
  | a15 α β => ![α, 0, β]
  | a16 ξ₁ ξ₂ ξ₃ => ![ξ₁, ξ₂, ξ₃]
  | a17 _ ξ₁ ξ₂ ξ₃ => ![ξ₁, ξ₂, ξ₃]
  | a18 _ β γ => ![1, β, γ]
  | a19 _ β => ![0, 1, β]
  | a20 _ β => ![0, 0, β]
  | a21 _ ξ₁ ξ₂ ξ₃ => ![ξ₁, ξ₂, ξ₃]
  | a22 _ _ ξ₁ ξ₂ ξ₃ => ![ξ₁, ξ₂, ξ₃]
  | a23 _ _ _ ξ₁ ξ₂ ξ₃ => ![ξ₁, ξ₂, ξ₃]

/-- The algebra `𝒜[ξ]` (second column). -/
def mult (X : MainAlg) : Mult (Fin 3 → ℂ) := withXi E X.alg.mult X.xi

/-- The multiplication table of the third column (`e₂e₂`, `e₂e₃`, `e₃e₂`, `e₃e₃`). -/
def tbl : MainAlg → Mult (Fin 3 → ℂ)
  | a01 => unitTable 0 0 0 0
  | a02 => unitTable 0 (E 0) (-E 0) 0
  | a03 => unitTable 0 (E 1) (-E 1) 0
  | a04 => unitTable 0 (E 0 + E 1) (-E 0 - E 1) 0
  | a05 α => unitTable 0 (α • E 1) (-(α • E 1)) (E 0)
  | a06 α => unitTable 0 (E 0 + α • E 1) (-E 0 - α • E 1) (E 0)
  | a07 α => unitTable 0 (α • E 0 + E 2) (-(α • E 0) - E 2) (E 0)
  | a08 α => unitTable 0 ((1 + α) • E 0 + E 1) ((1 - α) • E 0 - E 1) (E 0)
  | a09 α β => unitTable 0 ((1 + α) • E 0 + β • E 2) ((1 - α) • E 0 - β • E 2) (E 0)
  | a10 => unitTable (E 2) 0 0 0
  | a11 => unitTable (E 2) (E 0) (-E 0) 0
  | a12 α => unitTable (E 2) (α • E 0 + E 2) (-(α • E 0) - E 2) 0
  | a13 α => unitTable (E 2) (α • E 0 + E 1) (-(α • E 0) - E 1) 0
  | a14 α β _ => unitTable (E 0 + E 2) (α • E 0 + β • E 1) (-(α • E 0) - β • E 1) 0
  | a15 α β => unitTable (E 0 + E 2) (α • E 0 + β • E 2) (-(α • E 0) - β • E 2) 0
  | a16 ξ₁ ξ₂ ξ₃ => unitTable (E 2) ((1 + ξ₁) • E 0 + ξ₂ • E 1 + ξ₃ • E 2)
      ((1 - ξ₁) • E 0 - ξ₂ • E 1 - ξ₃ • E 2) 0
  | a17 α ξ₁ ξ₂ ξ₃ => unitTable (α • E 0 + E 2) (ξ₁ • E 0 + ξ₂ • E 1 + ξ₃ • E 2)
      (-(ξ₁ • E 0) - ξ₂ • E 1 - ξ₃ • E 2) (E 0)
  | a18 α β γ => unitTable (α • E 0 + E 1) (E 0 + β • E 1 + γ • E 2)
      (-E 0 - β • E 1 - γ • E 2) 0
  | a19 α β => unitTable (α • E 0 + E 1) (E 1 + β • E 2) (-E 1 - β • E 2) 0
  | a20 α β => unitTable (α • E 0 + E 1) (β • E 2) (-(β • E 2)) 0
  | a21 α ξ₁ ξ₂ ξ₃ => unitTable (α • E 0 + E 1) ((1 + ξ₁) • E 0 + ξ₂ • E 1 + ξ₃ • E 2)
      ((1 - ξ₁) • E 0 - ξ₂ • E 1 - ξ₃ • E 2) 0
  | a22 α β ξ₁ ξ₂ ξ₃ => unitTable (α • E 0 + E 1) ((β + ξ₁) • E 0 + ξ₂ • E 1 + ξ₃ • E 2)
      ((β - ξ₁) • E 0 - ξ₂ • E 1 - ξ₃ • E 2) (E 0)
  | a23 α β γ ξ₁ ξ₂ ξ₃ => unitTable (α • E 0 + E 2) ((β + ξ₁) • E 0 + ξ₂ • E 1 + ξ₃ • E 2)
      ((β - ξ₁) • E 0 - ξ₂ • E 1 - ξ₃ • E 2) (γ • E 0 + E 1)

/-- The identifications of the Main Theorem (and coincidence):
`A₀₅^α, A₀₆^α, A₀₇^α, A₁₃^α`: `α ∼ -α`; `A₀₉^{α,β}`: `(α,β) ∼ (±α,±β)`;
`A₁₄^{α,β}`: `(α,β) ∼ (-α,β)`; `A₁₅^{α,β}`: `(α,β) ∼ (-α,-β)`;
`A₁₆`: `(ξ₁,ξ₂,ξ₃) ∼ (ξ₁,εξ₂,ε²ξ₃)`, `ε³ = 1`;
`A₁₇`: `(α,ξ₁,ξ₂,ξ₃) ∼ (ε²α,ε³ξ₁,ε²ξ₂,εξ₃)`, `ε⁴ = 1`;
`A₂₂`: `(β,ξ₁,ξ₂,ξ₃) ∼ (-β,-ξ₁,-ξ₂,ξ₃)`;
`A₂₃`: `(α,γ,ξ₁,ξ₂,ξ₃) ∼ (ε²α,εγ,ξ₁,ε²ξ₂,εξ₃)` and `∼ (εγ,ε²α,-ξ₁,-εξ₃,-ε²ξ₂)`, `ε³ = 1`. -/
def Rel : MainAlg → MainAlg → Prop
  | a01, a01 => True
  | a02, a02 => True
  | a03, a03 => True
  | a04, a04 => True
  | a05 α, a05 α' => α' = α ∨ α' = -α
  | a06 α, a06 α' => α' = α ∨ α' = -α
  | a07 α, a07 α' => α' = α ∨ α' = -α
  | a08 α, a08 α' => α' = α
  | a09 α β, a09 α' β' => (α' = α ∨ α' = -α) ∧ (β' = β ∨ β' = -β)
  | a10, a10 => True
  | a11, a11 => True
  | a12 α, a12 α' => α' = α
  | a13 α, a13 α' => α' = α ∨ α' = -α
  | a14 α β _, a14 α' β' _ => β' = β ∧ (α' = α ∨ α' = -α)
  | a15 α β, a15 α' β' => (α' = α ∧ β' = β) ∨ (α' = -α ∧ β' = -β)
  | a16 ξ₁ ξ₂ ξ₃, a16 ξ₁' ξ₂' ξ₃' =>
      ∃ ε : ℂ, ε ^ 3 = 1 ∧ ξ₁' = ξ₁ ∧ ξ₂' = ε * ξ₂ ∧ ξ₃' = ε ^ 2 * ξ₃
  | a17 α ξ₁ ξ₂ ξ₃, a17 α' ξ₁' ξ₂' ξ₃' =>
      ∃ ε : ℂ, ε ^ 4 = 1 ∧ α' = ε ^ 2 * α ∧ ξ₁' = ε ^ 3 * ξ₁ ∧ ξ₂' = ε ^ 2 * ξ₂ ∧ ξ₃' = ε * ξ₃
  | a18 α β γ, a18 α' β' γ' => α' = α ∧ β' = β ∧ γ' = γ
  | a19 α β, a19 α' β' => α' = α ∧ β' = β
  | a20 α β, a20 α' β' => α' = α ∧ β' = β
  | a21 α ξ₁ ξ₂ ξ₃, a21 α' ξ₁' ξ₂' ξ₃' => α' = α ∧ ξ₁' = ξ₁ ∧ ξ₂' = ξ₂ ∧ ξ₃' = ξ₃
  | a22 α β ξ₁ ξ₂ ξ₃, a22 α' β' ξ₁' ξ₂' ξ₃' => α' = α ∧
      ((β' = β ∧ ξ₁' = ξ₁ ∧ ξ₂' = ξ₂ ∧ ξ₃' = ξ₃) ∨
        (β' = -β ∧ ξ₁' = -ξ₁ ∧ ξ₂' = -ξ₂ ∧ ξ₃' = ξ₃))
  | a23 α β γ ξ₁ ξ₂ ξ₃, a23 α' β' γ' ξ₁' ξ₂' ξ₃' => β' = β ∧ ∃ ε : ℂ, ε ^ 3 = 1 ∧
      ((α' = ε ^ 2 * α ∧ γ' = ε * γ ∧ ξ₁' = ξ₁ ∧ ξ₂' = ε ^ 2 * ξ₂ ∧ ξ₃' = ε * ξ₃) ∨
        (α' = ε * γ ∧ γ' = ε ^ 2 * α ∧ ξ₁' = -ξ₁ ∧ ξ₂' = -(ε * ξ₃) ∧ ξ₃' = -(ε ^ 2 * ξ₂)))
  | _, _ => False

/-! ### The list is the union of the lists of Propositions 7–10 -/

def ofN : PropN → MainAlg
  | .a01_000 => a01
  | .a01_100 => a02
  | .a01_010 => a03
  | .a01_110 => a04
  | .a02_0a0 α => a05 α
  | .a02_1a0 α => a06 α
  | .a02_a01 α => a07 α
  | .a03_a10 α => a08 α
  | .a03_a0b α β => a09 α β

def ofA : PropA → MainAlg
  | .a04_0 => a10
  | .a04_e1 => a11
  | .a04_a01 α => a12 α
  | .a04_a10 α => a13 α
  | .a05_ab0 α β h => a14 α β h
  | .a05_a0b α β => a15 α β
  | .a06 ξ₁ ξ₂ ξ₃ => a16 ξ₁ ξ₂ ξ₃
  | .a07 α ξ₁ ξ₂ ξ₃ => a17 α ξ₁ ξ₂ ξ₃

def ofD : PropD → MainAlg
  | .a08_1 α β γ => a18 α β γ
  | .a08_01 α β => a19 α β
  | .a08_00 α β => a20 α β
  | .a09 α ξ₁ ξ₂ ξ₃ => a21 α ξ₁ ξ₂ ξ₃
  | .a10 α β ξ₁ ξ₂ ξ₃ => a22 α β ξ₁ ξ₂ ξ₃

theorem cases' (X : MainAlg) : (∃ P, X = ofN P) ∨ (∃ P, X = ofA P) ∨ (∃ P, X = ofD P) ∨
    ∃ α β γ ξ₁ ξ₂ ξ₃ : ℂ, X = a23 α β γ ξ₁ ξ₂ ξ₃ := by
  cases X with
  | a01 => exact Or.inl ⟨.a01_000, rfl⟩
  | a02 => exact Or.inl ⟨.a01_100, rfl⟩
  | a03 => exact Or.inl ⟨.a01_010, rfl⟩
  | a04 => exact Or.inl ⟨.a01_110, rfl⟩
  | a05 α => exact Or.inl ⟨.a02_0a0 α, rfl⟩
  | a06 α => exact Or.inl ⟨.a02_1a0 α, rfl⟩
  | a07 α => exact Or.inl ⟨.a02_a01 α, rfl⟩
  | a08 α => exact Or.inl ⟨.a03_a10 α, rfl⟩
  | a09 α β => exact Or.inl ⟨.a03_a0b α β, rfl⟩
  | a10 => exact Or.inr (Or.inl ⟨.a04_0, rfl⟩)
  | a11 => exact Or.inr (Or.inl ⟨.a04_e1, rfl⟩)
  | a12 α => exact Or.inr (Or.inl ⟨.a04_a01 α, rfl⟩)
  | a13 α => exact Or.inr (Or.inl ⟨.a04_a10 α, rfl⟩)
  | a14 α β h => exact Or.inr (Or.inl ⟨.a05_ab0 α β h, rfl⟩)
  | a15 α β => exact Or.inr (Or.inl ⟨.a05_a0b α β, rfl⟩)
  | a16 a b c => exact Or.inr (Or.inl ⟨.a06 a b c, rfl⟩)
  | a17 α a b c => exact Or.inr (Or.inl ⟨.a07 α a b c, rfl⟩)
  | a18 α β γ => exact Or.inr (Or.inr (Or.inl ⟨.a08_1 α β γ, rfl⟩))
  | a19 α β => exact Or.inr (Or.inr (Or.inl ⟨.a08_01 α β, rfl⟩))
  | a20 α β => exact Or.inr (Or.inr (Or.inl ⟨.a08_00 α β, rfl⟩))
  | a21 α a b c => exact Or.inr (Or.inr (Or.inl ⟨.a09 α a b c, rfl⟩))
  | a22 α β a b c => exact Or.inr (Or.inr (Or.inl ⟨.a10 α β a b c, rfl⟩))
  | a23 α β γ a b c => exact Or.inr (Or.inr (Or.inr ⟨α, β, γ, a, b, c, rfl⟩))

theorem mult_ofN (P : PropN) : (ofN P).mult = P.mult := by cases P <;> rfl
theorem mult_ofA (P : PropA) : (ofA P).mult = P.mult := by cases P <;> rfl
theorem mult_ofD (P : PropD) : (ofD P).mult = P.mult := by cases P <;> rfl

theorem rel_ofN (P Q : PropN) : (ofN P).Rel (ofN Q) ↔ P.Rel Q := by
  cases P <;> cases Q <;> exact Iff.rfl
theorem rel_ofA (P Q : PropA) : (ofA P).Rel (ofA Q) ↔ P.Rel Q := by
  cases P <;> cases Q <;> exact Iff.rfl
theorem rel_ofD (P Q : PropD) : (ofD P).Rel (ofD Q) ↔ P.Rel Q := by
  cases P <;> cases Q <;> exact Iff.rfl

theorem family_ofN (P : PropN) : (ofN P).alg.family ≤ 3 := by
  cases P <;> simp [ofN, alg, Thm5Alg.family]
theorem family_ofA (P : PropA) : 4 ≤ (ofA P).alg.family ∧ (ofA P).alg.family ≤ 7 := by
  cases P <;> simp [ofA, alg, Thm5Alg.family]
theorem family_ofD (P : PropD) : 8 ≤ (ofD P).alg.family ∧ (ofD P).alg.family ≤ 10 := by
  cases P <;> simp [ofD, alg, Thm5Alg.family]
theorem family_a23 (α β γ ξ₁ ξ₂ ξ₃ : ℂ) : (a23 α β γ ξ₁ ξ₂ ξ₃).alg.family = 11 := rfl

theorem family_eq_of_rel {X Y : MainAlg} (h : X.Rel Y) : X.alg.family = Y.alg.family := by
  cases X <;> cases Y <;> first | rfl | exact (h : False).elim

end MainAlg

open MainAlg

theorem Thm5Alg.family_eq_of_rel {X Y : Thm5Alg} (h : X.Rel Y) : X.family = Y.family := by
  cases X <;> cases Y <;> first | rfl | exact (h : False).elim

theorem MainAlg.family_eq_of_isomorphic {X Y : MainAlg} (h : Isomorphic X.mult Y.mult) :
    X.alg.family = Y.alg.family := by
  have := Isomorphic.symm_mult h
  rw [MainAlg.mult, MainAlg.mult, symm_withXi X.alg.isCommutative,
    symm_withXi Y.alg.isCommutative] at this
  exact Thm5Alg.family_eq_of_rel ((theorem5_isomorphic_iff _ _).1 this)

theorem MainAlg.iff_of_family_ne {X Y : MainAlg} (h : X.alg.family ≠ Y.alg.family) :
    Isomorphic X.mult Y.mult ↔ X.Rel Y :=
  iff_of_false (fun hi => h (family_eq_of_isomorphic hi)) (fun hr => h (family_eq_of_rel hr))

/-! ## Theorem 11 -/

/-- **Theorem 11** (Main Theorem), the third column: the algebra `𝒜[ξ]` of the second column
has the multiplication table of the third column. -/
theorem MainAlg.mult_eq_tbl (X : MainAlg) : X.mult = X.tbl := by
  cases X <;>
    simp only [MainAlg.mult, MainAlg.tbl, MainAlg.alg, MainAlg.xi, Thm5Alg.mult, A01, A02, A03,
      A04, A05, A06, A07, A08, A09, A10, A11, withXi_commTable] <;>
    congr 1 <;> ext k <;> fin_cases k <;> simp

/-- **Theorem 11** (Main Theorem), existence: every complex 3-dimensional unital algebra is
isomorphic to one of the algebras `A₀₁, …, A₂₃` of the list.
(Uses the cited existence part of Theorem 5.) -/
theorem mainTheorem_existence (thm5 : Theorem5Existence.{u}) (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    ∃ X : MainAlg, Isomorphic m X.mult := by
  obtain ⟨A, ξ, hA5, -, hmA⟩ := corollary4_i thm5 V m hdim hu
  obtain ⟨X, rfl⟩ := (Thm5Alg.inTheorem5List_iff A).1 hA5
  cases X with
  | a01 => obtain ⟨P, hP⟩ := normal_A01 ξ; exact ⟨ofN P, by rw [mult_ofN]; exact hmA.trans hP⟩
  | a02 => obtain ⟨P, hP⟩ := normal_A02 ξ; exact ⟨ofN P, by rw [mult_ofN]; exact hmA.trans hP⟩
  | a03 => obtain ⟨P, hP⟩ := normal_A03 ξ; exact ⟨ofN P, by rw [mult_ofN]; exact hmA.trans hP⟩
  | a04 => obtain ⟨P, hP⟩ := normal_A04 ξ; exact ⟨ofA P, by rw [mult_ofA]; exact hmA.trans hP⟩
  | a05 => obtain ⟨P, hP⟩ := normal_A05 ξ; exact ⟨ofA P, by rw [mult_ofA]; exact hmA.trans hP⟩
  | a06 => obtain ⟨P, hP⟩ := normal_A06 ξ; exact ⟨ofA P, by rw [mult_ofA]; exact hmA.trans hP⟩
  | a07 α =>
    obtain ⟨P, hP⟩ := normal_A07 α ξ; exact ⟨ofA P, by rw [mult_ofA]; exact hmA.trans hP⟩
  | a08 α =>
    obtain ⟨P, hP⟩ := normal_A08 α ξ; exact ⟨ofD P, by rw [mult_ofD]; exact hmA.trans hP⟩
  | a09 α =>
    obtain ⟨P, hP⟩ := normal_A09 α ξ; exact ⟨ofD P, by rw [mult_ofD]; exact hmA.trans hP⟩
  | a10 α β =>
    obtain ⟨P, hP⟩ := normal_A10 α β ξ; exact ⟨ofD P, by rw [mult_ofD]; exact hmA.trans hP⟩
  | a11 α β γ =>
    exact ⟨.a23 α β γ (ξ 0) (ξ 1) (ξ 2),
      hmA.trans (withXi_iso_of_eq (by rw [vec3_ext]; simp [MainAlg.xi]))⟩

/-- **Theorem 11** (Main Theorem), second part: two algebras of the list are isomorphic if and
only if they coincide or are related by one of the identifications of the table. -/
theorem mainTheorem_isomorphic_iff (X Y : MainAlg) : Isomorphic X.mult Y.mult ↔ X.Rel Y := by
  rcases X.cases' with ⟨P, rfl⟩ | ⟨P, rfl⟩ | ⟨P, rfl⟩ | ⟨a, b, c, x, y, z, rfl⟩ <;>
    rcases Y.cases' with ⟨Q, rfl⟩ | ⟨Q, rfl⟩ | ⟨Q, rfl⟩ | ⟨a', b', c', x', y', z', rfl⟩
  · rw [mult_ofN, mult_ofN, rel_ofN]; exact proposition7_isomorphic_iff P Q
  · exact iff_of_family_ne (by have := family_ofN P; have := family_ofA Q; omega)
  · exact iff_of_family_ne (by have := family_ofN P; have := family_ofD Q; omega)
  · exact iff_of_family_ne (by have := family_ofN P; rw [family_a23]; omega)
  · exact iff_of_family_ne (by have := family_ofA P; have := family_ofN Q; omega)
  · rw [mult_ofA, mult_ofA, rel_ofA]; exact proposition8_isomorphic_iff P Q
  · exact iff_of_family_ne (by have := family_ofA P; have := family_ofD Q; omega)
  · exact iff_of_family_ne (by have := family_ofA P; rw [family_a23]; omega)
  · exact iff_of_family_ne (by have := family_ofD P; have := family_ofN Q; omega)
  · exact iff_of_family_ne (by have := family_ofD P; have := family_ofA Q; omega)
  · rw [mult_ofD, mult_ofD, rel_ofD]; exact proposition9_isomorphic_iff P Q
  · exact iff_of_family_ne (by have := family_ofD P; rw [family_a23]; omega)
  · exact iff_of_family_ne (by have := family_ofN Q; rw [family_a23]; omega)
  · exact iff_of_family_ne (by have := family_ofA Q; rw [family_a23]; omega)
  · exact iff_of_family_ne (by have := family_ofD Q; rw [family_a23]; omega)
  · exact proposition10_isomorphic_iff a b c x y z a' b' c' x' y' z'

/-- **Theorem 11** (Main Theorem), both parts together. -/
theorem mainTheorem (thm5 : Theorem5Existence.{u}) :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (m : Mult V), finrank ℂ V = 3 → IsUnital m →
      ∃ X : MainAlg, Isomorphic m X.mult) ∧
    ∀ X Y : MainAlg, Isomorphic X.mult Y.mult ↔ X.Rel Y :=
  ⟨fun V _ _ m hdim hu => mainTheorem_existence thm5 V m hdim hu, mainTheorem_isomorphic_iff⟩

/-- In the table of the Main Theorem `A₁₄^{α,β}` with `β = 0` would coincide with `A₁₅^{α,0}`
(both are `𝒜₀₅[(α,0,0)]`); therefore `β ≠ 0` for `A₁₄^{α,β}` (as in Proposition 8). -/
theorem mainTheorem_A14_zero (α : ℂ) :
    withXi E A05 ![α, 0, 0] = (MainAlg.a15 α 0).mult := rfl

/-! ## Remark 12 -/

/-- **Remark 12**: a unital multiplication on `ℂ³` with unit `e₁` is the same as the four products
`e_ie_j`, `2 ≤ i, j ≤ 3`, i.e. `12` structure constants. -/
def remark12_multEquiv :
    {m : Mult (Fin 3 → ℂ) // IsUnitOf m (E 0)} ≃ (Fin 2 → Fin 2 → Fin 3 → ℂ) where
  toFun m := ![![m.1 (E 1) (E 1), m.1 (E 1) (E 2)], ![m.1 (E 2) (E 1), m.1 (E 2) (E 2)]]
  invFun T := ⟨unitTable (T 0 0) (T 0 1) (T 1 0) (T 1 1), unitTable_isUnitOf _ _ _ _⟩
  left_inv m := by
    refine Subtype.ext (LinearMap.ext_basis E E fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp only [unitTable, ofTable_basis] <;>
      first | rfl | exact ((m.2 _).1).symm | exact ((m.2 _).2).symm
  right_inv T := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp only [unitTable, ofTable_basis] <;> rfl

theorem remark12_finrank_mult : finrank ℂ (Fin 2 → Fin 2 → Fin 3 → ℂ) = 12 := by
  simp [Module.finrank_pi_fintype]

/-- **Remark 12**: a linear map fixing `e₁` is the same as the images of `e₂, e₃` (`6`
coordinates). -/
def remark12_mapEquiv :
    {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) // g (E 0) = E 0} ≃ (Fin 2 → Fin 3 → ℂ) where
  toFun g := ![g.1 (E 1), g.1 (E 2)]
  invFun p := ⟨mkMap (p 0) (p 1), mkMap_E0 _ _⟩
  left_inv g := Subtype.ext ((eq_mkMap_iff _ _).2 ⟨g.2, rfl, rfl⟩).symm
  right_inv p := by
    funext i
    fin_cases i
    · exact mkMap_E1 _ _
    · exact mkMap_E2 _ _

theorem remark12_finrank_maps : finrank ℂ (Fin 2 → Fin 3 → ℂ) = 6 := by
  simp [Module.finrank_pi_fintype]

/-! ## Remark 13 -/

theorem sub_mem_canonComp {V : Type*} [AddCommGroup V] [Module ℂ V] {m : Mult V} {e : V}
    (h6 : tau m e = 6) (x : V) : x - ((1 / 6 : ℂ) * tau m x) • e ∈ canonComp m := by
  rw [canonComp, LinearMap.mem_ker, map_sub, map_smul, h6, smul_eq_mul]
  ring

theorem proj_unit {V : Type*} [AddCommGroup V] [Module ℂ V] {m : Mult V} {e : V}
    (h6 : tau m e = 6) : proj m e h6 e = 0 := by
  apply Subtype.ext
  rw [proj_apply, h6]
  norm_num

/-- **Remark 13** ([EK, Remark 5]): the canonical non-unital kernel of a unital algebra with unit
`e` is obtained by subtracting the trace part `a(x) = ⅙ (tr L_x + tr R_x) = ⅙ τ(x)`: for the
elements `x' = x - a(x)e`, `y' = y - a(y)e` of `V(𝔄)`,
`μ_V(x', y') = (xy - a(x)y - a(y)x)'` (the `V(𝔄)`-component). -/
theorem mu_unitization {V : Type*} [AddCommGroup V] [Module ℂ V] {m : Mult V} {e : V}
    (he : IsUnitOf m e) (h6 : tau m e = 6) (x y : V) :
    mu m e h6 ⟨_, sub_mem_canonComp h6 x⟩ ⟨_, sub_mem_canonComp h6 y⟩ =
      proj m e h6 (m x y - ((1 / 6 : ℂ) * tau m x) • y - ((1 / 6 : ℂ) * tau m y) • x) := by
  rw [mu_apply]
  have key : m (x - ((1 / 6 : ℂ) * tau m x) • e) (y - ((1 / 6 : ℂ) * tau m y) • e) =
      (m x y - ((1 / 6 : ℂ) * tau m x) • y - ((1 / 6 : ℂ) * tau m y) • x) +
        (((1 / 6 : ℂ) * tau m x) * ((1 / 6 : ℂ) * tau m y)) • e := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, (he _).1, (he _).2]
    module
  simp only [key, map_add, map_smul, proj_unit, smul_zero, add_zero]

/-- The unitization `D₄(α,β)♯` of the algebra `D₄(α,β)` of [Volkov2019]:
`e₂e₂ = e₂`, `e₂e₃ = (1-α)e₂ + βe₃`, `e₃e₂ = αe₂ + (1-β)e₃`. -/
def D4sharp (α β : ℂ) : Mult (Fin 3 → ℂ) :=
  unitTable (E 1) ((1 - α) • E 1 + β • E 2) (α • E 1 + (1 - β) • E 2) 0

/-- `ξ = (α-β, 2β-1, ½-α)`. -/
def D4xi (α β : ℂ) : Fin 3 → ℂ := ![α - β, 2 * β - 1, 1 / 2 - α]

/-- The basis `e₁, e₂' = ½e₁ - e₃, e₃' = e₁ - 2e₂`. -/
def D4map : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := mkMap ((1 / 2 : ℂ) • E 0 - E 2) (E 0 - (2 : ℂ) • E 1)

theorem D4map_isIso (α β : ℂ) :
    IsIso (withXi E (A10 (-1 / 4) (1 / 2)) (D4xi α β)) (D4sharp α β) D4map := by
  refine ⟨bijective_of_detBarCoord (mkMap_E0 _ _) ?_, isMultiplicative_of_basis fun i j => ?_⟩
  · rw [detBarCoord_E, D4map, mkMap_E1, mkMap_E2]
    norm_num
  · have hg0 : D4map (E 0) = E 0 := mkMap_E0 _ _
    have hg1 : D4map (E 1) = (1 / 2 : ℂ) • E 0 - E 2 := mkMap_E1 _ _
    have hg2 : D4map (E 2) = E 0 - (2 : ℂ) • E 1 := mkMap_E2 _ _
    rw [map_eq_of_unit hg0, map_eq_of_unit hg0 (E i), map_eq_of_unit hg0 (E j), hg1, hg2, A10,
      withXi_commTable, D4sharp, unitTable_apply, unitTable_apply]
    fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
      simp [D4xi, Matrix.vecHead, Matrix.vecTail] <;> ring
/-- **Remark 13**: `D₄(α,β)♯ ≅ 𝒜₁₀^{-1/4,1/2}[(α-β, 2β-1, ½-α)]` (in the basis
`e₁, e₂' = ½e₁ - e₃, e₃' = e₁ - 2e₂`). -/
theorem remark13_iso (α β : ℂ) :
    Isomorphic (D4sharp α β) (withXi E (A10 (-1 / 4) (1 / 2)) (D4xi α β)) :=
  Isomorphic.symm ⟨LinearEquiv.ofBijective D4map (D4map_isIso α β).1, (D4map_isIso α β).2⟩

/-- Transport of the type of the canonical non-unital kernel along an isomorphism. -/
theorem hasType_of_isMultiplicative {m m' : Mult (Fin 3 → ℂ)} (ψ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (hψ : IsMultiplicative m' m ψ) (hψe : ψ (E 0) = E 0) (h6 : tau (symm m) (E 0) = 6)
    (h6' : tau (symm m') (E 0) = 6) {t : KernelType} (ht : HasType m' (E 0) h6' t) :
    HasType m (E 0) h6 t := by
  have hψs : IsMultiplicative (symm m') (symm m) ψ := fun x y => by
    simp only [symm_apply, map_smul, map_add]
    rw [hψ x y, hψ y x]
  exact (mu_isomorphic h6' h6 ψ hψs hψe).symm.trans ht

/-- **Remark 13**: the canonical non-unital kernel of `D₄(α,β)♯` is of type `D`. -/
theorem remark13_type (α β : ℂ) :
    HasType (D4sharp α β) (E 0)
      (tau_symm_unit (Module.finrank_fin_fun ℂ) (unitTable_isUnitOf _ _ _ _)) .D :=
  hasType_of_isMultiplicative (LinearEquiv.ofBijective D4map (D4map_isIso α β).1)
    (D4map_isIso α β).2 (mkMap_E0 _ _) _ _
    (proposition9_type (.a10 (-1 / 4) (1 / 2) (α - β) (2 * β - 1) (1 / 2 - α)))

/-- **Remark 13**: the algebras `D₄(α,β)♯` are pairwise non-isomorphic. -/
theorem remark13_pairwise (α β α' β' : ℂ) :
    Isomorphic (D4sharp α β) (D4sharp α' β') ↔ α' = α ∧ β' = β := by
  constructor
  · intro h
    have h' := ((remark13_iso α β).symm.trans h).trans (remark13_iso α' β')
    have hR := (proposition9_isomorphic_iff (.a10 (-1 / 4) (1 / 2) (α - β) (2 * β - 1) (1 / 2 - α))
      (.a10 (-1 / 4) (1 / 2) (α' - β') (2 * β' - 1) (1 / 2 - α'))).1 h'
    simp only [PropD.Rel] at hR
    obtain ⟨-, ⟨-, h0, h1, -⟩ | ⟨h, -⟩⟩ := hR
    · exact ⟨by linear_combination h0 + h1 / 2, by linear_combination h1 / 2⟩
    · norm_num at h
  · rintro ⟨rfl, rfl⟩
    exact Isomorphic.refl _

/-- **Remark 13**: the commutative part of `D₄(α,β)♯` is `D₄(½,½)♯`. -/
theorem remark13_symm (α β : ℂ) : symm (D4sharp α β) = D4sharp (1 / 2) (1 / 2) := by
  refine LinearMap.ext_basis E E fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide only [symm_apply, D4sharp, unitTable, ofTable_basis] <;>
    ext k <;> fin_cases k <;> simp <;> ring

/-- **Remark 13**: `½[e₂, e₃] = ½((1-2α)e₂ + (2β-1)e₃)` in `D₄(α,β)♯`. -/
theorem remark13_bracket (α β : ℂ) :
    (1 / 2 : ℂ) • bracket (D4sharp α β) (E 1) (E 2) =
      (1 / 2 : ℂ) • ((1 - 2 * α) • E 1 + (2 * β - 1) • E 2) := by
  simp +decide only [bracket_apply, D4sharp, unitTable, ofTable_basis]
  ext k; fin_cases k <;> simp <;> ring


/-- **Remark 13**: `D₄(½,½)♯ ≅ 𝒜₁₀^{-1/4,1/2}`. -/
theorem remark13_half : Isomorphic (D4sharp (1 / 2) (1 / 2)) (A10 (-1 / 4) (1 / 2)) := by
  have h := remark13_iso (1 / 2) (1 / 2)
  have h0 : D4xi (1 / 2) (1 / 2) = 0 := by
    ext k; fin_cases k <;> simp [D4xi]
  rwa [h0, withXi_zero (A := A10 (-1 / 4) (1 / 2)) (commTable_isCommutative _ _ _)] at h

end UnitalAlgebras3
