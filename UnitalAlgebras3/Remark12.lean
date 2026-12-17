import UnitalAlgebras3.Section2_5
import Mathlib.Algebra.Polynomial.Roots

/-!
# Remark 12, completed

"A `3`-dimensional unital algebra is determined by the products `e_ie_j`, `2 ≤ i,j ≤ 3`, i.e. by
`12` structure constants, and the group of linear maps fixing `e₁` has dimension `6`; this agrees
with the six parameters of the generic family `𝒜₁₁^{α,β,γ}[ξ]`."

* `12` structure constants: `remark12_multEquiv`, `remark12_finrank_mult` (Section 2.5);
* the group `G = {g ∈ GL(𝔄) | g(e₁) = e₁}` is in bijection with the set `{det ≠ 0}` of pairs
  `(g(e₂), g(e₃))` (`remark12_groupEquiv`), an open (`remark12_isOpen`) and dense
  (`remark12_dense`) subset of the `6`-dimensional space `(ℂ³)²` (`remark12_finrank_maps`): `G` is
  a `6`-dimensional group;
* `12 - 6 = 6` (`remark12_count`) is the number of parameters of `𝒜₁₁^{α,β,γ}[ξ] = A₂₃`; different
  parameters give different tables (`remark12_family_injective`), and every isomorphism class meets
  the family in at most `6` points (`remark12_class_card`): the family is `6`-dimensional up to
  isomorphism.
-/

noncomputable section

namespace UnitalAlgebras3

open Module

/-- `det(ḡ)` in terms of `p = (g(e₂), g(e₃))`. -/
def det23 (p : Fin 2 → Fin 3 → ℂ) : ℂ := p 0 1 * p 1 2 - p 0 2 * p 1 1

/-- **Remark 12**: the group of linear automorphisms of `ℂ³` fixing `e₁` is the set of pairs
`(g(e₂), g(e₃)) ∈ (ℂ³)²` with `det(ḡ) ≠ 0`. -/
def remark12_groupEquiv :
    {g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) // g (E 0) = E 0} ≃
      {p : Fin 2 → Fin 3 → ℂ // det23 p ≠ 0} where
  toFun g := ⟨![g.1 (E 1), g.1 (E 2)], by
    have := detBarCoord_ne_zero (b := E) (b' := E) (g := (g.1 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)))
      g.1.injective g.2
    rw [detBarCoord_E] at this
    simpa [det23] using this⟩
  invFun p := ⟨LinearEquiv.ofBijective (mkMap (p.1 0) (p.1 1))
      (bijective_of_detBarCoord (mkMap_E0 _ _) (by
        rw [detBarCoord_E, mkMap_E1, mkMap_E2]; exact p.2)), mkMap_E0 _ _⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    exact ((eq_mkMap_iff _ _).2 ⟨g.2, rfl, rfl⟩).symm
  right_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact mkMap_E1 _ _
    · exact mkMap_E2 _ _

theorem continuous_det23 : Continuous det23 := by
  unfold det23; fun_prop

/-- **Remark 12**: `{det ≠ 0}` is open in `(ℂ³)²`. -/
theorem remark12_isOpen : IsOpen {p : Fin 2 → Fin 3 → ℂ | det23 p ≠ 0} :=
  isOpen_ne_fun continuous_det23 continuous_const

/-- **Remark 12**: `{det ≠ 0}` is dense in `(ℂ³)²`. -/
theorem remark12_dense : Dense {p : Fin 2 → Fin 3 → ℂ | det23 p ≠ 0} := by
  rw [Metric.dense_iff]
  intro p r hr
  let D0 : Fin 2 → Fin 3 → ℂ := ![![0, 1, 0], ![0, 0, 1]]
  have hdet : ∀ t : ℂ, det23 (p + t • D0) = (p 0 1 + t) * (p 1 2 + t) - p 0 2 * p 1 1 := by
    intro t; simp [det23, D0]
  have hD : ‖D0‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [D0]
  have hball : ∀ k : ℝ, 1 < k → p + (((r / k : ℝ)) : ℂ) • D0 ∈ Metric.ball p r := by
    intro k hk
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hr.le (by linarith))]
    calc r / k * ‖D0‖ ≤ r / k * 1 := by
          gcongr
      _ < r := by rw [mul_one, div_lt_iff₀ (by linarith)]; nlinarith
  by_contra hne
  have hzero : ∀ k : ℝ, 1 < k → det23 (p + (((r / k : ℝ)) : ℂ) • D0) = 0 := by
    intro k hk
    by_contra h
    exact hne ⟨_, hball k hk, h⟩
  have h2 := hzero 2 (by norm_num)
  have h3 := hzero 3 (by norm_num)
  have h4 := hzero 4 (by norm_num)
  rw [hdet] at h2 h3 h4
  push_cast at h2 h3 h4
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e23 : (r / 2 - r / 3) * (r / 2 + r / 3 + p 0 1 + p 1 2) = 0 := by
    linear_combination h2 - h3
  have e24 : (r / 2 - r / 4) * (r / 2 + r / 4 + p 0 1 + p 1 2) = 0 := by
    linear_combination h2 - h4
  have n23 : (r : ℂ) / 2 - r / 3 ≠ 0 := by
    intro h; apply hr0; linear_combination 6 * h
  have n24 : (r : ℂ) / 2 - r / 4 ≠ 0 := by
    intro h; apply hr0; linear_combination 4 * h
  have f23 := (mul_eq_zero.1 e23).resolve_left n23
  have f24 := (mul_eq_zero.1 e24).resolve_left n24
  apply hr0
  linear_combination 12 * (f23 - f24)

/-- **Remark 12**: `12 - 6 = 6`, the number of parameters `α, β, γ, ξ₁, ξ₂, ξ₃` of
`𝒜₁₁^{α,β,γ}[ξ]`. -/
theorem remark12_count :
    finrank ℂ (Fin 2 → Fin 2 → Fin 3 → ℂ) - finrank ℂ (Fin 2 → Fin 3 → ℂ) =
      finrank ℂ (Fin 6 → ℂ) := by
  rw [remark12_finrank_mult, remark12_finrank_maps]; simp

/-- **Remark 12**: the family `𝒜₁₁^{α,β,γ}[(ξ₁,ξ₂,ξ₃)]` is parametrized injectively by `ℂ⁶`. -/
theorem remark12_family_injective (α β γ x y z α' β' γ' x' y' z' : ℂ)
    (h : (MainAlg.a23 α β γ x y z).mult = (MainAlg.a23 α' β' γ' x' y' z').mult) :
    α = α' ∧ β = β' ∧ γ = γ' ∧ x = x' ∧ y = y' ∧ z = z' := by
  rw [MainAlg.mult_eq_tbl, MainAlg.mult_eq_tbl] at h
  have k11 := LinearMap.congr_fun₂ h (E 1) (E 1)
  have k12 := LinearMap.congr_fun₂ h (E 1) (E 2)
  have k21 := LinearMap.congr_fun₂ h (E 2) (E 1)
  have k22 := LinearMap.congr_fun₂ h (E 2) (E 2)
  simp only [MainAlg.tbl, unitTable_apply] at k11 k12 k21 k22
  have a0 := congrFun k11 0
  have b0 := congrFun k12 0
  have b1 := congrFun k12 1
  have b2 := congrFun k12 2
  have c0 := congrFun k21 0
  have d0 := congrFun k22 0
  simp at a0 b0 b1 b2 c0 d0
  refine ⟨a0, by linear_combination (b0 + c0) / 2, d0, by linear_combination (b0 - c0) / 2, b1,
    b2⟩

/-- **Remark 12**: every isomorphism class meets the family `𝒜₁₁^{α,β,γ}[ξ]` in at most `6`
points. -/
theorem remark12_class_card (α β γ x y z : ℂ) :
    ∃ F : Finset (ℂ × ℂ × ℂ × ℂ × ℂ × ℂ), F.card ≤ 6 ∧
      ∀ α' β' γ' x' y' z' : ℂ,
        Isomorphic (MainAlg.a23 α β γ x y z).mult (MainAlg.a23 α' β' γ' x' y' z').mult →
          (α', β', γ', x', y', z') ∈ F := by
  classical
  let R : Finset ℂ := (Polynomial.nthRoots 3 (1 : ℂ)).toFinset
  let f : ℂ × Bool → ℂ × ℂ × ℂ × ℂ × ℂ × ℂ := fun q =>
    if q.2 then (q.1 ^ 2 * α, β, q.1 * γ, x, q.1 ^ 2 * y, q.1 * z)
    else (q.1 * γ, β, q.1 ^ 2 * α, -x, -(q.1 * z), -(q.1 ^ 2 * y))
  refine ⟨(R ×ˢ (Finset.univ : Finset Bool)).image f, ?_, ?_⟩
  · calc ((R ×ˢ (Finset.univ : Finset Bool)).image f).card
        ≤ (R ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
      _ = R.card * 2 := by rw [Finset.card_product]; rfl
      _ ≤ 3 * 2 := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 1)
      _ = 6 := by norm_num
  · intro α' β' γ' x' y' z' h
    have hR := (mainTheorem_isomorphic_iff _ _).1 h
    simp only [MainAlg.Rel] at hR
    obtain ⟨hβ, ε, hε, hc⟩ := hR
    have hεR : ε ∈ R := by
      simp only [R, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (by norm_num)).2 hε
    rw [Finset.mem_image]
    rcases hc with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨(ε, true), Finset.mem_product.2 ⟨hεR, Finset.mem_univ _⟩, by
        simp [f, h1, h2, h3, h4, h5, hβ]⟩
    · exact ⟨(ε, false), Finset.mem_product.2 ⟨hεR, Finset.mem_univ _⟩, by
        simp [f, h1, h2, h3, h4, h5, hβ]⟩

end UnitalAlgebras3
