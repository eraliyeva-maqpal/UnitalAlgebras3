import UnitalAlgebras3.Lemma3

/-!
# The footnote of the Introduction and the end of Remark 13: the list of [KV, Theorem 3]

[KV] = I. Kaygorodov, Yu. Volkov, *The variety of two-dimensional algebras over an algebraically
closed field*, Canad. J. Math. 71 (2019). Its Theorem 3 says: every non-trivial `2`-dimensional
algebra is represented by a unique structure of the list `F` (`VAlg`). The footnote of the paper
claims:

1. the two-parameter family `D₄(α,β)`: `e₁e₁ = e₁`, `e₁e₂ = (1-α)e₁ + βe₂`,
   `e₂e₁ = αe₁ + (1-β)e₂` of pairwise non-isomorphic algebras of class `D` is missing
   (`D4_not_in_list`, `D4_pairwise`, `D4_classD`);
2. it is lost in the case `c¹₁₂ + c¹₂₁ ≠ 0`, `c²₁₂ + c²₂₁ = 1` of the proof of [KV, Lemma 7]
   (`lemma7_lost_case`);
3. `E₃(α,β,-1) ≅ E₃(β,α,-1)` (`E3_duplicate`), and `-1` lies in every set `k*_{>1}` of
   representatives used in [KV] (`neg_one_mem_reps`), so the uniqueness claim of [KV, Theorem 3]
   fails (`KV_theorem3_uniqueness_fails`).

The list `F` is copied from [KV, Theorem 3] (basis `e₁, e₂` = `E2 0, E2 1`). The families are
taken here with arbitrary parameters, which makes `D4_not_in_list` stronger than needed.
-/

noncomputable section

set_option maxHeartbeats 8000000

namespace UnitalAlgebras3

open Module

/-- A `2`-dimensional table: `e₁e₁ = p`, `e₁e₂ = q`, `e₂e₁ = r`, `e₂e₂ = s`. -/
def tab2 (p q r s : Fin 2 → ℂ) : Mult (Fin 2 → ℂ) := ofTable2 ![![p, q], ![r, s]]

@[simp] theorem tab2_apply0 (p q r s x y : Fin 2 → ℂ) :
    tab2 p q r s x y 0 = x 0 * y 0 * p 0 + x 0 * y 1 * q 0 + x 1 * y 0 * r 0 + x 1 * y 1 * s 0 := by
  simp [tab2, ofTable2_apply]

@[simp] theorem tab2_apply1 (p q r s x y : Fin 2 → ℂ) :
    tab2 p q r s x y 1 = x 0 * y 0 * p 1 + x 0 * y 1 * q 1 + x 1 * y 0 * r 1 + x 1 * y 1 * s 1 := by
  simp [tab2, ofTable2_apply]

/-- The structures of the list `F` of [KV, Theorem 3] (with arbitrary parameters). -/
inductive VAlg
  | A1 (α : ℂ)
  | A2
  | A3
  | A4 (α : ℂ)
  | B1 (α : ℂ)
  | B2 (α : ℂ)
  | B3
  | C (α β : ℂ)
  | D1 (α β : ℂ)
  | D2 (α β : ℂ)
  | D3 (α β : ℂ)
  | E1 (α β γ δ : ℂ)
  | E2 (α β γ : ℂ)
  | E3 (α β γ : ℂ)
  | E4
  | E5 (α : ℂ)

/-- The multiplication tables of [KV, Theorem 3]. -/
def VAlg.mult : VAlg → Mult (Fin 2 → ℂ)
  | .A1 α => tab2 ![1, 1] ![0, α] ![0, 1 - α] ![0, 0]
  | .A2 => tab2 ![0, 1] ![0, 1] ![0, -1] ![0, 0]
  | .A3 => tab2 ![0, 1] ![0, 0] ![0, 0] ![0, 0]
  | .A4 α => tab2 ![α, 1] ![1, α] ![-1, 0] ![0, 0]
  | .B1 α => tab2 ![0, 0] ![1 - α, 1] ![α, -1] ![0, 0]
  | .B2 α => tab2 ![0, 0] ![1 - α, 0] ![α, 0] ![0, 0]
  | .B3 => tab2 ![0, 0] ![0, 1] ![0, -1] ![0, 0]
  | .C α β => tab2 ![0, 1] ![1 - α, β] ![α, -β] ![0, 1]
  | .D1 α β => tab2 ![1, 0] ![1 - α, β] ![α, -β] ![0, 0]
  | .D2 α β => tab2 ![1, 0] ![0, α] ![0, β] ![0, 0]
  | .D3 α β => tab2 ![1, 0] ![1, α] ![-1, β] ![0, 0]
  | .E1 α β γ δ => tab2 ![1, 0] ![α, β] ![γ, δ] ![0, 1]
  | .E2 α β γ => tab2 ![1, 0] ![1 - α, β] ![α, γ] ![0, 1]
  | .E3 α β γ => tab2 ![1, 0] ![(1 - α) * γ, β / γ] ![α * γ, (1 - β) / γ] ![0, 1]
  | .E4 => tab2 ![1, 0] ![1, 1] ![0, 0] ![0, 1]
  | .E5 α => tab2 ![1, 0] ![1 - α, α] ![α, 1 - α] ![0, 1]

/-- `D₄(α,β)`: `e₁e₁ = e₁`, `e₁e₂ = (1-α)e₁ + βe₂`, `e₂e₁ = αe₁ + (1-β)e₂`, `e₂e₂ = 0`. -/
def D4 (α β : ℂ) : Mult (Fin 2 → ℂ) := tab2 ![1, 0] ![1 - α, β] ![α, 1 - β] ![0, 0]

/-! ## `D₄(α,β)` is of class `D` -/

theorem D4_idem (α β : ℂ) (x : Fin 2 → ℂ) (hx : D4 α β x x = x) : x = 0 ∨ x = E2 0 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp [D4] at h0 h1
  by_cases ht : x 1 = 0
  · rw [ht] at h0
    have : x 0 * (x 0 - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h | h
    · left; exact vec2_ext.2 ⟨by simp [h], by simp [ht]⟩
    · right; exact vec2_ext.2 ⟨by simp; linear_combination h, by simp [ht]⟩
  · exfalso
    have hs : x 0 = 1 := by
      have : x 1 * (x 0 - 1) = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ht)
    rw [hs] at h0
    exact ht (by linear_combination h0)

/-- `D₄(α,β)` belongs to the class `D`: its only nonzero idempotent is `e₁`, and its nonzero
elements with zero square are the nonzero multiples of `e₂`. -/
theorem D4_classD (α β : ℂ) :
    (∀ x, D4 α β x x = x → x = 0 ∨ x = E2 0) ∧ D4 α β (E2 0) (E2 0) = E2 0 ∧
      (∀ x, D4 α β x x = 0 ↔ ∃ c : ℂ, x = c • E2 1) := by
  refine ⟨D4_idem α β, vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩, fun x => ⟨fun h => ?_, ?_⟩⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [D4] at h0 h1
    have hs : x 0 = 0 := by
      have : x 0 ^ 2 = 0 := by linear_combination h0 - h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact ⟨x 1, vec2_ext.2 ⟨by simp [hs], by simp⟩⟩
  · rintro ⟨c, rfl⟩
    exact vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩

/-! ## `D₄(α,β)` is not in the list -/

/-- What an isomorphic copy of `D₄(α,β)` must contain: the image `i` of `e₁` is the only nonzero
idempotent, the image `n` of `e₂` is nonzero with `n² = 0`, and `in + ni = i + n`. -/
theorem D4_iso_invariant {α β : ℂ} {M : Mult (Fin 2 → ℂ)} (h : Isomorphic (D4 α β) M) :
    ∃ i n : Fin 2 → ℂ, i ≠ 0 ∧ M i i = i ∧ n ≠ 0 ∧ M n n = 0 ∧ M i n + M n i = i + n ∧
      ∀ x, M x x = x → x = 0 ∨ x = i := by
  obtain ⟨g, hg⟩ := h
  have hg' : ∀ x y, g (D4 α β x y) = M (g x) (g y) := fun x y => hg x y
  refine ⟨g (E2 0), g (E2 1), by simp, ?_, by simp, ?_, ?_, ?_⟩
  · rw [← hg']; congr 1; exact vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
  · rw [← hg']
    have : D4 α β (E2 1) (E2 1) = 0 := vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
    rw [this, map_zero]
  · rw [← hg', ← hg', ← map_add, ← map_add]; congr 1
    exact vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [← hg'] at hx
    rcases D4_idem α β y (g.injective hx) with rfl | rfl
    · left; simp
    · right; rfl

/-- **Footnote, first claim**: `D₄(α,β)` is not isomorphic to any structure of the list `F` of
[KV, Theorem 3] (whatever the parameters). -/
theorem D4_not_in_list (α β : ℂ) (X : VAlg) : ¬ Isomorphic (D4 α β) X.mult := by
  intro h
  obtain ⟨i, n, hi0, hii, hn0, hnn, hin, hU⟩ := D4_iso_invariant h
  have u0 := hU (E2 0)
  have u1 := hU (E2 1)
  have u01 := hU (E2 0 + E2 1)
  have hi0' : ¬ (i 0 = 0 ∧ i 1 = 0) := fun h => hi0 (vec2_ext.2 ⟨by simp [h.1], by simp [h.2]⟩)
  have hn0' : ¬ (n 0 = 0 ∧ n 1 = 0) := fun h => hn0 (vec2_ext.2 ⟨by simp [h.1], by simp [h.2]⟩)
  have a0 := congrFun hii 0
  have a1 := congrFun hii 1
  have b0 := congrFun hnn 0
  have b1 := congrFun hnn 1
  have c0 := congrFun hin 0
  have c1 := congrFun hin 1
  cases X <;> simp only [VAlg.mult, vec2_ext] at a0 a1 b0 b1 c0 c1 u0 u1 u01 <;>
    simp [tab2_apply0, tab2_apply1] at a0 a1 b0 b1 c0 c1 u0 u1 u01 <;> grind

/-- **Footnote**: the algebras `D₄(α,β)` are pairwise non-isomorphic. -/
theorem D4_pairwise (α β α' β' : ℂ) : Isomorphic (D4 α β) (D4 α' β') ↔ α = α' ∧ β = β' := by
  constructor
  · intro h
    obtain ⟨i, n, hi0, hii, hn0, hnn, hin, hU⟩ := D4_iso_invariant h
    -- `i = e₁`, `n = c e₂`
    have hi : i = E2 0 := (D4_idem α' β' i hii).resolve_left hi0
    obtain ⟨c, rfl⟩ := ((D4_classD α' β').2.2 n).1 hnn
    subst hi
    obtain ⟨g, hg⟩ := h
    have hg' : ∀ x y, g (D4 α β x y) = D4 α' β' (g x) (g y) := fun x y => hg x y
    have he1 : g (E2 0) = E2 0 := by
      have := (D4_iso_invariant ⟨g, hg⟩)
      have hgi : D4 α' β' (g (E2 0)) (g (E2 0)) = g (E2 0) := by
        rw [← hg']; congr 1; exact vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
      exact (D4_idem α' β' _ hgi).resolve_left (by simp [vec2_ext])
    have he2 : ∃ d : ℂ, d ≠ 0 ∧ g (E2 1) = d • E2 1 := by
      have hgn : D4 α' β' (g (E2 1)) (g (E2 1)) = 0 := by
        rw [← hg']
        have : D4 α β (E2 1) (E2 1) = 0 := vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
        rw [this, map_zero]
      obtain ⟨d, hd⟩ := ((D4_classD α' β').2.2 _).1 hgn
      refine ⟨d, ?_, hd⟩
      rintro rfl
      simp at hd
    obtain ⟨d, hd0, hd⟩ := he2
    have k1 := hg' (E2 0) (E2 1)
    have k2 := hg' (E2 1) (E2 0)
    rw [he1, hd] at k1 k2
    have hk1 : D4 α β (E2 0) (E2 1) = (1 - α) • E2 0 + β • E2 1 :=
      vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
    have hk2 : D4 α β (E2 1) (E2 0) = α • E2 0 + (1 - β) • E2 1 :=
      vec2_ext.2 ⟨by simp [D4], by simp [D4]⟩
    rw [hk1, map_add, map_smul, map_smul, he1, hd] at k1
    rw [hk2, map_add, map_smul, map_smul, he1, hd] at k2
    have p0 := congrFun k1 0
    have p1 := congrFun k1 1
    have q0 := congrFun k2 0
    have q1 := congrFun k2 1
    simp [D4] at p0 p1 q0 q1
    have hd1 : d = 1 := by linear_combination -(p0 + q0)
    subst hd1
    exact ⟨by linear_combination q0, by linear_combination p1⟩
  · rintro ⟨rfl, rfl⟩; exact Isomorphic.refl _

/-! ## The lost case of the proof of [KV, Lemma 7] -/

/-- **Footnote, second claim**: an algebra with `e₁e₁ = e₁`, `e₂e₂ = 0`,
`e₁e₂ = c¹₁₂e₁ + c²₁₂e₂`, `e₂e₁ = c¹₂₁e₁ + c²₂₁e₂` in the case `c¹₁₂ + c¹₂₁ ≠ 0`,
`c²₁₂ + c²₂₁ = 1` has no nonzero idempotent other than `e₁` (the proof of [KV, Lemma 7] claims
one), it is isomorphic to `D₄(c¹₂₁/(c¹₁₂ + c¹₂₁), c²₁₂)`, hence to no structure of `F`. -/
theorem lemma7_lost_case (a b c d : ℂ) (hs : a + c ≠ 0) (ht : b + d = 1) :
    (∀ x, tab2 ![1, 0] ![a, b] ![c, d] ![0, 0] x x = x → x = 0 ∨ x = E2 0) ∧
      Isomorphic (D4 (c / (a + c)) b) (tab2 ![1, 0] ![a, b] ![c, d] ![0, 0]) ∧
      ∀ X : VAlg, ¬ Isomorphic (tab2 ![1, 0] ![a, b] ![c, d] ![0, 0]) X.mult := by
  have hiso : Isomorphic (D4 (c / (a + c)) b) (tab2 ![1, 0] ![a, b] ![c, d] ![0, 0]) := by
    refine iso2 (E2 0) ((a + c)⁻¹ • E2 1) (by simp [hs]) fun i j => ?_
    have hd : d = 1 - b := by linear_combination ht
    subst hd
    fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp [D4] <;> field_simp <;>
      ring
  refine ⟨fun x hx => ?_, hiso, fun X hX => D4_not_in_list _ _ X (hiso.trans hX)⟩
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp at h0 h1
  have ht1 : x 1 = 0 := by
    have e1 : x 1 * (x 0 - 1) = 0 := by linear_combination h1 - x 0 * x 1 * ht
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · have hx0 : x 0 = 1 := sub_eq_zero.1 h
      rw [hx0] at h0
      have : x 1 * (a + c) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_right hs
  rw [ht1] at h0
  have : x 0 * (x 0 - 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.1 this with h | h
  · left; exact vec2_ext.2 ⟨by simp [h], by simp [ht1]⟩
  · right; exact vec2_ext.2 ⟨by simp; linear_combination h, by simp [ht1]⟩

/-! ## `E₃(α,β,-1) ≅ E₃(β,α,-1)` -/

/-- **Footnote, third claim**: `E₃(α,β,-1) ≅ E₃(β,α,-1)` (by `e₁ ↔ e₂`). -/
theorem E3_duplicate (α β : ℂ) : Isomorphic (VAlg.E3 α β (-1)).mult (VAlg.E3 β α (-1)).mult := by
  refine iso2 (E2 1) (E2 0) (by simp) fun i j => ?_
  fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp [VAlg.mult] <;> ring

/-- For `α ≠ β` the structures `E₃(α,β,-1)` and `E₃(β,α,-1)` are different. -/
theorem E3_ne (α β : ℂ) (h : α ≠ β) : (VAlg.E3 α β (-1)).mult ≠ (VAlg.E3 β α (-1)).mult := by
  intro he
  have := congrFun (LinearMap.congr_fun₂ he (E2 0) (E2 1)) 0
  simp [VAlg.mult] at this
  exact h this

/-- A set of representatives of the orbits of `γ ↦ γ⁻¹` on `ℂ* \ {1}` (the set `k*_{>1}` of
[KV]). -/
def IsInvReps (R : Set ℂ) : Prop :=
  (∀ r ∈ R, r ≠ 0 ∧ r ≠ 1) ∧ ∀ a : ℂ, a ≠ 0 → a ≠ 1 → ∃! r, r ∈ R ∧ (r = a ∨ r = a⁻¹)

/-- `-1` is a fixed point of `γ ↦ γ⁻¹`, hence lies in every `k*_{>1}`. -/
theorem neg_one_mem_reps {R : Set ℂ} (hR : IsInvReps R) : (-1 : ℂ) ∈ R := by
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hR.2 (-1) (by norm_num) (by norm_num)
  rcases hr' with rfl | rfl
  · exact hr
  · simpa using hr

/-- **Footnote, third claim**: for every choice of `k*_{>1}` the list `F`
(`E₃(α,β,γ)`, `(α,β,γ) ∈ k² × k*_{>1}`) contains two different structures defining isomorphic
algebras, so the uniqueness statement of [KV, Theorem 3] fails. -/
theorem KV_theorem3_uniqueness_fails {R : Set ℂ} (hR : IsInvReps R) :
    ∃ α β γ α' β' γ' : ℂ, γ ∈ R ∧ γ' ∈ R ∧
      (VAlg.E3 α β γ).mult ≠ (VAlg.E3 α' β' γ').mult ∧
      Isomorphic (VAlg.E3 α β γ).mult (VAlg.E3 α' β' γ').mult :=
  ⟨0, 1, -1, 1, 0, -1, neg_one_mem_reps hR, neg_one_mem_reps hR, E3_ne 0 1 (by norm_num),
    E3_duplicate 0 1⟩

end UnitalAlgebras3
