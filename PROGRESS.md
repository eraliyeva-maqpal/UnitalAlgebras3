# PROGRESS: формализация статьи «Classification of 3-dimensional unital algebras»

Статья: M. Eraliyeva, I. Kaygorodov, *Classification of 3-dimensional unital algebras*
(источник: `3dim_by_sym_ver2.tex`, 1194 строки; PDF `_atual__maqpal_project (64).pdf`, 20 стр.;
нумерация утверждений в PDF и в .tex совпадает: единый счётчик 1–21).

Проект: `UnitalAlgebras3` (Lean 4 + Mathlib). Формализованы введение и разделы 1.1–3.2, всё в одном проекте; соответствие «статья — файл — теорема» — в `UnitalAlgebras3.lean` (без `sorry`, `admit`, `axiom`). **Итог (16.12.2026): все 48 утверждений (21 нумерованное + 27 ненумерованных, список в `Audit/Statements.lean`) доказаны полностью, без гипотез.** Цитируемые результаты [EK] доказаны: `theorem5Existence : Theorem5Existence` (`Theorem5Exist.lean`), `ekLemma3 : EKLemma3` (`Lemma3.lean`); 21 теорема, сформулированная с ними как с гипотезами, имеет безусловный вариант `Final.*` (`Final.lean`). Утверждения о списке [Volkov2019] — `Volkov.lean`; Замечание 12 — `Remark12.lean`; [pop] и NJ ⊂ PA в общем виде — `General.lean`. Ниже в таблицах пометки «гипотеза `Theorem5Existence`/`EKLemma3`» относятся к исходным формулировкам; см. раздел «Доформализация».

## Доформализация (16.12.2026)

| Пункт | Файл | Главные объявления | Статус |
|---|---|---|---|
| Thm 5, существование ([EK, Thm 11]) | `Theorem5Exist.lean` | `theorem5Existence`, `commTable_classify`, `normal_N/A/D/E` | [x] T3 |
| [EK, Lemma 3] | `Lemma3.lean` | `lemma3_traceless`, `ekLemma3`, `exists_kernel`, `kernelModel_iso_eq` | [x] T3, без [Volkov2019] |
| Rem 12 (размерность группы, 6 параметров) | `Remark12.lean` | `remark12_groupEquiv`, `remark12_isOpen`, `remark12_dense`, `remark12_count`, `remark12_family_injective`, `remark12_class_card` | [x] T3 (выбранное прочтение) |
| Сноска, Rem 13h ([Volkov2019]) | `Volkov.lean` | `VAlg`, `D4_not_in_list`, `D4_pairwise`, `D4_classD`, `lemma7_lost_case`, `E3_duplicate`, `KV_theorem3_uniqueness_fails` | [x] T3 |
| [pop] в общем виде | `General.lean` | `popov_general` | [x] T3 |
| NJ ⊂ PA в общем виде | `General.lean` | `IsJordan.isPowerAssociative`, `IsNoncommJordan.isPowerAssociative` | [x] T3 |
| Безусловные формулировки (21 теорема) | `Final.lean` | `Final.theorem5`, `Final.mainTheorem`, `Final.corollary4_i`, `Final.proposition7_existence` … `Final.corollary17_B`, `Final.type_existsUnique`, `Final.type_invariant` | [x] T3 |

## Легенда

Статус: `[ ]` не начато · `[~]` формулировка написана (`sorry`) · `[x]` доказано.
Уровень проверки (после формализации): T0 не проверено · T1 прочитано · T2 вычислено (точная арифметика) ·
T3 ядро Lean, без `sorry` · T4 T3 + сверка формулировки с текстом статьи.

Тип: **new** — новый результат статьи; **cited** — взят из [EK] = Eraliyeva–Kaygorodov,
*Classification of 3-dimensional unital commutative algebras* (arXiv:2610.18689); в Lean такие
утверждения войдут явными гипотезами, а не `axiom`.

Соглашения статьи: поле ℂ; алгебры не обязательно ассоциативны и коммутативны; единица `e₁`;
в таблицах указаны только `eᵢeⱼ`, `2 ≤ i,j ≤ 3`; `ξ = (ξ₀,ξ₁,ξ₂) = ξ₀e₁+ξ₁e₂+ξ₂e₃`.

## Сводка

| Раздел | Определения | Леммы | Предложения | Теоремы | Следствия | Замечания | Строки таблиц |
|---|---|---|---|---|---|---|---|
| Введение | – | – | – | – | – | – | – (3 заявления A–C) |
| 1. Preliminaries | 1 (+3 ненумер.) | 2, 3, 6 | – | 5 (cited) | 4 | – | 4 + 11 + 9 пунктов |
| 2. Main part | – | – | 7, 8, 9, 10 | 11 | – | 12, 13 | 9+8+5+1 + 23 + 8 |
| 3. Corollaries | 7 ненумер. | 14, 19 | – | 20, 21 | 15, 16, 17, 18 | – | 3×23 + 23 |
| **Итого** | 1 нумер. | 5 | 4 | 4 | 5 | 2 | ≈ 190 строк |

---

## Введение (ненумерованное)

| ID | Утверждение | Где доказано | Статус |
|---|---|---|---|
| I.A | Классификация: `𝔄` определяется парой `(𝔄⁺, ξ)`; классы при фиксированном `𝔄⁺` — орбиты скрученного действия `ξ ↦ det(ḡ)⁻¹ g(ξ)`; список `A₀₁…A₂₃` | Cor 4, Thm 11 | [x] T3 (`intro_A_determined`, `intro_A_orbits`; `intro_A_classification` — гипотеза `Theorem5Existence`) |
| I.B | Варианты: всякая унитальная некоммутативная ассоциативная алгебра ≅ `T₂`; единственная неассоциативная ассосимметрическая = `A₁₅^{0,1}`; некоммутативная алгебра флексибельна ⇔ некоммутативно-йорданова; power-associative ⇒ Jordan-admissible | §3.1 | [x] T3 (`intro_B_T2`, `intro_B_assosymmetric`, `intro_B_semiAlternative`, `intro_B_flexible`, `intro_B_powerAssociative`; гипотеза `Theorem5Existence`) |
| I.C | `𝒜[ξ]` проста ⇔ ни один характер `𝒜` не обращается в 0 на `ξ`; идемпотенты `𝒜[ξ]` = идемпотенты `𝒜` | Thm 20, 21 | [x] T3 (`intro_C_simple`, `intro_C_idempotents`) |
| I.abs | Аннотация: 6 алгебр, 6 одно-, 5 двух-, 2 трёх-, 2 четырёх-, 1 пяти-, 1 шестипараметрическое семейство (пересчёт по Thm 11: {01,02,03,04,10,11}; {05,06,07,08,12,13}; {09,14,15,19,20}; {16,18}; {17,21}; {22}; {23}) | подсчёт | [x] T3 (`abstract_count`, `MainAlg.ext_index_params`, `MainAlg.exists_index_params`; коммутативный случай — `abstract_commutative`) |
| I.fn | Сноска: в списке [Volkov2019, Thm 3] пропущено семейство `D₄(α,β)`; `E₃(α,β,−1) ≅ E₃(β,α,−1)` | Remark 13 | [x] T3: `D4_classD`, `D4_pairwise`, `D4_not_in_list`, `lemma7_lost_case`, `E3_duplicate`, `E3_ne`, `neg_one_mem_reps`, `KV_theorem3_uniqueness_fails` (`Volkov.lean`) |

---

## 1. Preliminaries

Ненумерованные определения и факты:

| ID | Содержание | Тип | Статус |
|---|---|---|---|
| 1.0a | `x∘y := ½(xy+yx)`, `[x,y] := xy−yx`; `𝔄⁺ = (𝔄,∘)` — унитальная коммутативная алгебра с той же единицей; `[·,·]` знакопеременно, `[e₁,x]=0`; `xy = x∘y + ½[x,y]` | new (тривиально) | [x] T3 |
| 1.0b | `ḡ` — индуцированное отображение `𝒜/ℂe₁ → 𝒜'/ℂe₁`, `det(ḡ) = ps − qr` | def | [x] T3 |
| 1.0c | Свойства `𝒜[ξ]`: унитальна, `𝒜[ξ]⁺ = 𝒜`, `[e₂,e₃]=2ξ`, коммутативна ⇔ `ξ=0`, `𝒜[0]=𝒜` | new | [x] T3 |

### 1.1 Symmetric and skew-symmetric parts

Файл: [`UnitalAlgebras3/Section1_1.lean`](UnitalAlgebras3/Section1_1.lean). Всё без `sorry`;
`#print axioms` для всех 87 объявлений — только `propext, Classical.choice, Quot.sound`
(вывод: [`Audit/Section1_1Axioms.out.txt`](Audit/Section1_1Axioms.out.txt)).

| № | Label | Вид | Содержание | Зависит от | Статус |
|---|---|---|---|---|---|
| Def 1 | – | definition | Алгебра `𝒜[ξ]`: таблица `𝒜`, кроме `e₂e₃ = (e₂e₃)_𝒜 + ξ`, `e₃e₂ = (e₂e₃)_𝒜 − ξ` | – | [x] T3 |
| Lem 2 | `lem:decomp1` | lemma, new | В базисе `e₁,e₂,e₃` (`e₁` — единица) `𝔄 = 𝔄⁺[ξ]`, `ξ = ½[e₂,e₃]` | 1.0a | [x] T3 |
| Lem 3 | `lem:decomp2` | lemma, new | `g: 𝒜[ξ] → 𝒜'[ξ']` изоморфизм ⇔ `g: 𝒜 → 𝒜'` изоморфизм и `g(ξ) = det(ḡ) ξ'` | 1.0a, 1.0b | [x] T3 |
| Cor 4 | `cor:reduction` | corollary, new | Всякая `𝔄 ≅ 𝒜[ξ]`, `𝒜 ≅ 𝔄⁺` из списка Thm 5; `𝒜[ξ] ≅ 𝒜'[ξ']` ⇔ ∃ изоморфизм `g` с `ξ' = det(ḡ)⁻¹g(ξ)`; классы ↔ орбиты действия `g⋆ξ := det(ḡ)⁻¹g(ξ)` группы `Aut(𝒜)` | Lem 2, 3, Thm 5 | [x] T3 (Thm 5 — гипотеза) |

**Соответствие Lean ↔ статья (§1.1).**

| Статья | Lean |
|---|---|
| алгебра на `V` | `Mult V := V →ₗ[ℂ] V →ₗ[ℂ] V` (без ассоциативности и коммутативности) |
| `e₁` — единица; унитальна; коммутативна | `IsUnitOf m e`, `IsUnital m`, `IsCommutative m` |
| изоморфизм (линейное `g`) / изоморфны | `IsIso m m' g` (биекция + мультипликативность) / `Isomorphic m m'` (∃ `≃ₗ`) |
| `x∘y`, `[x,y]`, `𝔄⁺` | `symm m`, `bracket m` |
| 1.0a | `symm_unital_commutative`, `bracket_self`, `bracket_unit`, `mul_eq_symm_add_bracket` |
| базис `e₁,e₂,e₃` | `b : Basis (Fin 3) ℂ V`, `e₁ = b 0`, `e₂ = b 1`, `e₃ = b 2`; `ξ = (ξ₀,ξ₁,ξ₂)` = `b.repr ξ 0/1/2` |
| Def 1, `𝒜[ξ]` | `withXi b A ξ` (через таблицу `ofTable`) |
| 1.0c | `withXi_properties` |
| `ḡ`, `det(ḡ)` (на `𝒜/ℂe₁`, базис `ē₂, ē₃`) | `gBar`, `detBar` (через `Submodule.mapQ`, `quotBasis`, `LinearMap.toMatrix`, `Matrix.det`) |
| «Explicitly … `det(ḡ) = ps − qr`» | `detBar_eq : detBar … = detBarCoord …` |
| Lemma 2 | `lemma2` |
| Lemma 3 | `lemma3` |
| алгебры `𝒜₀₁ … 𝒜₁₁^{α,β,γ}` Thm 5 | `A01 … A11` на `ℂ³` (`commTable`), предикат `InTheorem5List` |
| Thm 5 (существование), cited [EK, Thm 11] | доказано: `theorem5Existence` (`Theorem5Exist.lean`); безусловно `Final.theorem5` |
| Cor 4, первое утверждение | `corollary4_i` |
| Cor 4, второе утверждение | `corollary4_ii` (общая форма `isomorphic_withXi_iff`) |
| `Aut(𝒜)`, `g⋆ξ`, это действие группы | `Aut A`, `star`, `star_one`, `star_mul`, `twistedAction` |
| Cor 4, третье утверждение (биекция классов и орбит) | `corollary4_iii` (общая форма `isoClasses_equiv_orbits`) |

**Замечания о точности формулировок (нужна сверка автором для T4).**

1. «3-мерность» задаётся базисом `Basis (Fin 3) ℂ V`; в `corollary4_i`, где базиса нет, — гипотезой
   `finrank ℂ V = 3`.
2. Def 1 в статье предполагает, что `𝒜` унитальна и коммутативна с единицей `e₁`; само определение
   таблицы этих гипотез не требует, поэтому они стоят в каждом утверждении о `𝒜[ξ]`.
3. `det(ḡ)` определён как в статье: определитель индуцированного отображения фактор-пространств в
   базисах `ē₂, ē₃`. Он существует только при `g(e₁) = e₁`, поэтому в Лемме 3 и в Cor 4(ii)
   доказательство `hg : g(e₁) = e₁` входит в формулировку явно (`∃ hg, …`). Изоморфизм всегда
   переводит единицу в единицу (`IsIso.map_unit`), так что это ничего не ограничивает.
4. Cor 4(i): из Thm 5 используется только часть «всякая алгебра изоморфна одной из списка». Она
   взята гипотезой `Theorem5Existence` (cited, не доказана в Lean); универсум — тот же, что у `V`.
5. Cor 4(ii), (iii) сформулированы для алгебр списка Thm 5 со стандартным базисом `ℂ³`
   (`InTheorem5List`); общие версии — для любых унитальных коммутативных `𝒜` с базисом.
6. Cor 4(iii): «орбиты действия» — классы отношения `ξ ~ ξ' ⇔ ∃ g ∈ Aut(𝒜), g⋆ξ' = ξ`
   (`orbitSetoid`). То, что `⋆` — действие группы, доказано (`star_one`, `star_mul`,
   `twistedAction`). Экземпляр `MulAction` в формулировке не используется: подгруппа
   `Aut A ≤ (V ≃ₗ V)` уже действует на `V` стандартно (`g • ξ = g ξ`), и запись через `•` была бы
   двусмысленной.
7. `[e₂,e₃] = 2ξ`, `xy = x∘y + ½[x,y]` и т. п. верны дословно; кроме того, доказана формула
   `[x,y] = 2ω(x,y)ξ` (`bracket_withXi`), которая в статье появляется только в §3.

### 1.2 The canonical non-unital kernel

Файл: [`UnitalAlgebras3/Section1_2.lean`](UnitalAlgebras3/Section1_2.lean). Без `sorry`; `#print axioms`
для всех 39 объявлений: 38 — `propext, Classical.choice, Quot.sound`, `KernelType` — без аксиом
(вывод: [`Audit/Section1_2Axioms.out.txt`](Audit/Section1_2Axioms.out.txt)).

| ID | Содержание | Тип | Lean | Статус |
|---|---|---|---|---|
| 1.2a | `τ(x) := tr L_x + tr R_x`; `τ` линейна, `τ(e₁)=6`, инвариантна относительно изоморфизмов | new | `tau`, `tau_unit`, `tau_iso` | [x] T3 |
| 1.2b | `tr L_x + tr R_x = 2 tr L°_x`; `V(𝔄) := ker τ = V(𝔄⁺)` | new | `tau_eq_two_trace_symm`, `canonComp`, `canonComp_symm` | [x] T3 |
| 1.2c | Каноническое неунитальное ядро `(V(𝔄), μ)`, `xy = φ(x,y)e₁ + μ(x,y)`; `tr μ(x,·) + tr μ(·,x) = 0`; симметризация ядра = ядро `𝔄⁺` | new | `phi`, `mu`, `mul_eq_phi_smul_add_mu`, `phi_mu_unique`, `finrank_canonComp`, `mu_traceless`, `symm_mu` | [x] T3 |
| 1.2d | [EK, Lemma 3]: ядро `𝔄⁺` изоморфно ровно одной из `N, A, D, E` (таблица ниже); тип — инвариант | cited | `ekLemma3`, `lemma3_traceless` (`Lemma3.lean`); `HasType`, `Final.type_existsUnique`, `Final.type_invariant` | [x] T3, без гипотез |
| 1.2e | Кососимметричная часть `μ` определяется `V`-компонентой `ξ` | new | `mu_skew` | [x] T3 |
| 1.2f | Доказательство [EK, Lemma 3] не зависит от списка [Volkov2019] | замечание | `ekLemma3` не использует [Volkov2019]; `Audit/Statements.lean` проверяет, что ни одно объявление вне `Volkov.lean` не зависит от него | [x] T3 (формальный аналог) |

Таблица бесследовых 2-мерных коммутативных алгебр (`kernelModel`; для всех четырёх доказаны
коммутативность `kernelModel_isCommutative` и бесследовость `kernelModel_traceless`):

| Строка | Алгебра | Таблица | Статус |
|---|---|---|---|
| K1 | **N** | все произведения нулевые | [x] T3 |
| K2 | **A** | `e₂e₂=e₃` | [x] T3 |
| K3 | **D** | `e₂e₂=e₂`, `e₂e₃=−e₃` | [x] T3 |
| K4 | **E** | `e₂e₂=e₃`, `e₃e₃=e₂` | [x] T3 |

**Замечания о точности формулировок §1.2 (для T4).**

1. `𝔄` — конечномерное пространство с `finrank = 3`, единицей `e` и условием `τ(e) = 6`
   (`h6`); последнее выводится из первых двух (`tau_unit`) и нужно, чтобы определить проекцию
   `π : z ↦ z − (τ(z)/6)e` на `V(𝔄)` вдоль `ℂe₁`.
2. «Канонический complement `V(𝔄⁺)` из [EK]» взят как `ker τ_{𝔄⁺}`; для коммутативной `𝒜`
   это `{x : tr L_x = 0}` (`tau_eq_two_trace_symm`). Совпадение с определением в [EK] не
   проверено (текст [EK] недоступен), это предположение о формулировке.
3. «Симметризация ядра 𝔄 есть ядро 𝔄⁺» доказано как равенство векторов в `V` для всех
   `x, y ∈ V(𝔄)` (подпространства `V(𝔄)` и `V(𝔄⁺)` равны, `canonComp_symm`).
4. [EK, Lemma 3] — гипотеза `EKLemma3` (существование и единственность типа для 3-мерных
   унитальных коммутативных алгебр). Без неё доказаны: модели `N, A, D, E` коммутативны и
   бесследовы, изоморфные алгебры имеют изоморфные ядра (`mu_isomorphic`).
5. `mu_skew`: `μ(x,y) − μ(y,x) = 2ω(x,y)·π(ξ)`, `ξ = ½[e₂,e₃]`. Гипотезы статьи
   `e₂, e₃ ∈ V(𝔄)` оставлены в формулировке (`_hb1`, `_hb2`), но для доказательства не нужны:
   формула верна для любого базиса с `e₁` — единицей.

### 1.3 Unital commutative algebras and their isomorphisms

Файл: [`UnitalAlgebras3/Section1_3.lean`](UnitalAlgebras3/Section1_3.lean). Список Thm 5 оформлен как тип
`Thm5Alg` (`a01, …, a11 α β γ`) с умножением `Thm5Alg.mult` (= `A01 … A11` из §1.1).

**Theorem 5** (`thm:comm`, cited [EK, Theorem 11]). Всякая комплексная 3-мерная унитальная коммутативная
алгебра изоморфна одной из:

| Строка | Алгебра | Таблица (`2≤i,j≤3`) | Ядро | Статус |
|---|---|---|---|---|
| C01 | `𝒜₀₁` | все нулевые | N | [x] T3 (таблица: `A01`; ядро: `theorem5_kernel`) |
| C02 | `𝒜₀₂` | `e₃e₃=e₁` | N | [x] T3 |
| C03 | `𝒜₀₃` | `e₂e₃=e₁`, `e₃e₃=e₁` | N | [x] T3 |
| C04 | `𝒜₀₄` | `e₂e₂=e₃` | A | [x] T3 |
| C05 | `𝒜₀₅` | `e₂e₂=e₁+e₃` | A | [x] T3 |
| C06 | `𝒜₀₆` | `e₂e₂=e₃`, `e₂e₃=e₁` | A | [x] T3 |
| C07 | `𝒜₀₇^α` | `e₂e₂=αe₁+e₃`, `e₃e₃=e₁` | A | [x] T3 |
| C08 | `𝒜₀₈^α` | `e₂e₂=αe₁+e₂` | D | [x] T3 |
| C09 | `𝒜₀₉^α` | `e₂e₂=αe₁+e₂`, `e₂e₃=e₁` | D | [x] T3 |
| C10 | `𝒜₁₀^{α,β}` | `e₂e₂=αe₁+e₂`, `e₂e₃=βe₁`, `e₃e₃=e₁` | D | [x] T3 |
| C11 | `𝒜₁₁^{α,β,γ}` | `e₂e₂=αe₁+e₃`, `e₂e₃=βe₁`, `e₃e₃=γe₁+e₂` | E | [x] T3 |
| C-exist | Всякая 3-мерная унитальная коммутативная алгебра изоморфна одной из списка | | | [x] T3: `theorem5Existence` (`Theorem5Exist.lean`) |
| C-iso | Попарно неизоморфны, кроме: `𝒜₀₇^α≅𝒜₀₇^{−α}`, `𝒜₁₀^{α,β}≅𝒜₁₀^{α,−β}`, `𝒜₁₁^{α,β,γ}≅𝒜₁₁^{εα,β,ε²γ}≅𝒜₁₁^{γ,β,α}` (`ε³=1`) | | | [x] T3, **доказано** (`theorem5_isomorphic_iff`, через Лемму 6) |

Итог: `theorem5 (thm5 : Theorem5Existence)` — оба утверждения Thm 5; `theorem5_kernel` — столбец «canonical kernel».

Ненумерованное после Thm 5:

| ID | Содержание | Тип | Lean | Статус |
|---|---|---|---|---|
| 1.3a | Для `𝒜₀₁–𝒜₀₇`, `𝒜₁₁`: `V = ⟨e₂,e₃⟩`; для `𝒜₀₈–𝒜₁₀`: `V = ⟨3e₂−e₁, e₃⟩` | cited [EK, Prop 8] | `canonComp_eq_span_e2_e3`, `canonComp_eq_span_D` | [x] T3, доказано |
| 1.3b | [EK, Lemma 1]: изоморфизм отображает `V` на `V` и индуцирует изоморфизм ядер; [EK, Lemma 4]: `Aut` ядер N, A, D, E | cited | файл `Section1_3Phi.lean`: `theorem5_iso_kernel_phi` (алгебры Thm 5), общий вид — `IsIso.map_canonComp`, `IsIso.kernel_phi`; сохраняются `V`, `μ` и `φ`. [EK, Lemma 4] не нужна и не формализована | [x] T3, [EK, Lemma 1] доказана, без гипотез |

**Lemma 6** (`lem:isos`, new; в статье доказаны (C) и (G), остальные — «так же» из [EK]). В Lean доказаны все пункты
напрямую (без [EK]): `g(e₁)=e₁`, `g` сохраняет `τ`, далее полиномиальные уравнения на координаты `g(e₂), g(e₃)`.

| Пункт | Содержание | Lean | Статус |
|---|---|---|---|
| 6(A) | `Aut(𝒜₀₁) = GL(⟨e₂,e₃⟩)` | `lemma6_A` | [x] T3 |
| 6(B) | `Aut(𝒜₀₂) = {g(e₂)=pe₂, g(e₃)=re₂+se₃ : p≠0, s=±1}`, `det ḡ = ps` | `lemma6_B` | [x] T3 |
| 6(C) | `Aut(𝒜₀₃) = {g_t} ∪ {g_tσ}`, `g_t(e₂)=te₂`, `g_t(e₃)=((t−t⁻¹)/2)e₂+t⁻¹e₃`, `σ(e₂)=e₂−2e₃`, `σ(e₃)=−e₃`; `det ḡ_t=1`, `det σ̄=−1` | `lemma6_C`, `gT`, `sigma`, `detBar_gT`, `detBar_sigma` | [x] T3 |
| 6(D) | `Aut(𝒜₀₄) = {g(e₂)=pe₂+qe₃, g(e₃)=p²e₃ : p≠0}`, `det ḡ=p³` | `lemma6_D` | [x] T3 |
| 6(E) | `Aut(𝒜₀₅) = {g(e₂)=pe₂+qe₃, g(e₃)=e₃ : p=±1}`, `det ḡ=p` | `lemma6_E` | [x] T3 |
| 6(F) | `Aut(𝒜₀₆) = {g(e₂)=εe₂, g(e₃)=ε²e₃ : ε³=1}`, `det ḡ=1` | `lemma6_F` | [x] T3 |
| 6(G) | Изоморфизмы `𝒜₀₇^α → 𝒜₀₇^{α'}`: `g(e₂)=pe₂`, `g(e₃)=p²e₃`, `p⁴=1`, `α'=p²α`; `det ḡ=p³` | `lemma6_G` | [x] T3 |
| 6(H) | `Aut(𝒜₀₈^α) = {g(e₂)=e₂, g(e₃)=se₃ : s≠0}`; `Aut(𝒜₀₉^α)={Id}`; изоморфизмы `𝒜₁₀^{α,β}→𝒜₁₀^{α',β'}`: `g(e₂)=e₂, g(e₃)=se₃`, `α'=α`, `s=±1`, `β'=sβ`; `det ḡ=s` | `lemma6_H_A08`, `lemma6_H_A09`, `lemma6_H_A10` | [x] T3 |
| 6(I) | Изоморфизмы `𝒜₁₁^{α,β,γ}→𝒜₁₁^{α',β',γ'}`: `g(e₂)=ε²e₂, g(e₃)=εe₃`, `(α',β',γ')=(ε²α,β,εγ)`, `det=1`; и `g(e₂)=ε²e₃, g(e₃)=εe₂`, `(α',β',γ')=(εγ,β,ε²α)`, `det=−1`; `ε³=1` | `lemma6_I` | [x] T3 |
| 6(×) | «exactly»: между алгебрами разных строк изоморфизмов нет | `lemma6_cross` | [x] T3 |

**Замечания о точности формулировок §1.3 (для T4).**

1. Каждый пункт Леммы 6 сформулирован как «`g` — изоморфизм ⇔ `g(e₁)=e₁` и `g(e₂), g(e₃)` имеют указанный вид»
   (так в статье: «we list the linear maps `g` with `g(e₁)=e₁` by the images of `e₂` and `e₃`»).
   `det(ḡ)` — это `detBar` из §1.1.
2. Для семейств `𝒜₀₈^α`, `𝒜₀₉^α` в статье написано только `Aut`; в Lean формулировка взята для пары
   `α, α'` и содержит `α' = α`, то есть включает отсутствие изоморфизмов `𝒜₀₈^α → 𝒜₀₈^{α'}` при `α' ≠ α`
   (это следует из слов «exactly the following maps» и из Thm 5). Формула `det ḡ = s` в (H) отнесена и к `𝒜₀₈`, и к `𝒜₁₀`.
3. «Exactly the following maps» между разными строками таблицы оформлено отдельно: `lemma6_cross`.
4. Отождествления Thm 5 записаны как отношение `Thm5Alg.Rel` (порождённая ими эквивалентность, явно):
   `α'=±α`; `α'=α, β'=±β`; `β'=β` и `(α',γ') = (εα, ε²γ)` или `(εγ, ε²α)` при `ε³=1`.
5. Существование в Thm 5 — классификация [EK] — не доказывается и входит гипотезой `Theorem5Existence`.

---

## 2. Main part: classification

| ID | Содержание | Статус |
|---|---|---|
| 2.0 | Для `𝒜₀₁–𝒜₀₇`, `𝒜₁₁` условия `ξ₀=0` и `ξ₁=ξ₂=0` инвариантны относительно действия `⋆` | [x] T3, без гипотез (файл `Section2_0.lean`: `section2_map_unit_canonComp`, `section2_invariant` — для любых изоморфизмов `𝒜 → 𝒜'`, в том числе внутри семейств, `section2_invariant_star` — для `⋆`, `section2_invariant_isomorphic`) |

### 2.1 Case N — **Proposition 7** (`prop:N`, new; зависит от Thm 5, Cor 4, Lem 6(A–C))

Файл `UnitalAlgebras3/Section2_1.lean`. Список — `inductive PropN` (9 конструкторов),
`PropN.mult Y = withXi E Y.alg.mult Y.xi` (= `𝒜[ξ]`, `ξ = ξ₀e₁+ξ₁e₂+ξ₂e₃`).

| Строка | Алгебра | Lean | Статус |
|---|---|---|---|
| N1 | `𝒜₀₁[(0,0,0)]` | `PropN.a01_000` | [x] T3 |
| N2 | `𝒜₀₁[(1,0,0)]` | `PropN.a01_100` | [x] T3 |
| N3 | `𝒜₀₁[(0,1,0)]` | `PropN.a01_010` | [x] T3 |
| N4 | `𝒜₀₁[(1,1,0)]` | `PropN.a01_110` | [x] T3 |
| N5 | `𝒜₀₂[(0,α,0)]` | `PropN.a02_0a0 α` | [x] T3 |
| N6 | `𝒜₀₂[(1,α,0)]` | `PropN.a02_1a0 α` | [x] T3 |
| N7 | `𝒜₀₂[(α,0,1)]` | `PropN.a02_a01 α` | [x] T3 |
| N8 | `𝒜₀₃[(α,1,0)]` | `PropN.a03_a10 α` | [x] T3 |
| N9 | `𝒜₀₃[(α,0,β)]` | `PropN.a03_a0b α β` | [x] T3 |
| N-exist | Тип `N` ⇒ `𝔄 ≅` одной из N1–N9 | `proposition7_existence` (гипотеза `Theorem5Existence`) | [x] T3 |
| N-type | У всех N1–N9 ядро типа `N` (обратное включение) | `proposition7_type` | [x] T3 |
| N-iso | Отождествления: `𝒜₀₂[(0,α,0)]≅𝒜₀₂[(0,−α,0)]`, `𝒜₀₂[(1,α,0)]≅𝒜₀₂[(1,−α,0)]`, `𝒜₀₂[(α,0,1)]≅𝒜₀₂[(−α,0,1)]`, `𝒜₀₃[(α,0,β)]≅𝒜₀₃[(±α,0,±β)]`; остальные попарно неизоморфны | `proposition7_isomorphic_iff` (`PropN.Rel`) | [x] T3, без гипотез |

Вспомогательное: `isomorphic_withXi_of_isIso`, `exists_coords_of_isomorphic_withXi` (Cor 4 в
координатах), `normal_A01/A02/A03` (приведение `ξ` к нормальной форме, как в доказательстве статьи),
`coords_A01/A02/A03` (Лемма 6 (A)–(C) в координатах), `eq_N_of_isomorphic` (модель `N` не изоморфна
`A`, `D`, `E`). В `Section1_3` добавлена `theorem5_kernel'` (ядро `X.mult` ≅ модели без `symm`).

Замечания о точности:
1. Квадратный корень `β = √(2v₁v₂+v₂²)` берётся как `x ^ (1/2 : ℂ)` (главная ветвь); статья его не уточняет.
2. Отождествление `𝒜₀₃[(α,1,0)]` — только `α' = α`; статья его не выделяет, значит эти алгебры попарно неизоморфны — так и формализовано.
3. Существование использует цитированную часть Теоремы 5 (`Theorem5Existence`) как явную гипотезу; классификация изоморфизмов не использует гипотез.
### 2.2 Case A — **Proposition 8** (`prop:A3`, new; зависит от Lem 6(D–G))

Файл `UnitalAlgebras3/Section2_2.lean`. Список — `inductive PropA` (8 конструкторов),
`PropA.mult Y = withXi E Y.alg.mult Y.xi`.

| Строка | Алгебра | Lean | Статус |
|---|---|---|---|
| A1 | `𝒜₀₄[0]` | `PropA.a04_0` | [x] T3 |
| A2 | `𝒜₀₄[e₁]` | `PropA.a04_e1` | [x] T3 |
| A3 | `𝒜₀₄[(α,1,0)]` | `PropA.a04_a10 α` | [x] T3 |
| A4 | `𝒜₀₄[(α,0,1)]` | `PropA.a04_a01 α` | [x] T3 |
| A5 | `𝒜₀₅[(α,β,0)]`, `β≠0` | `PropA.a05_ab0 α β hβ` | [x] T3 |
| A6 | `𝒜₀₅[(α,0,β)]` | `PropA.a05_a0b α β` | [x] T3 |
| A7 | `𝒜₀₆[ξ]`, `ξ` произвольный | `PropA.a06 ξ₀ ξ₁ ξ₂` | [x] T3 |
| A8 | `𝒜₀₇^α[ξ]`, `ξ` произвольный | `PropA.a07 α ξ₀ ξ₁ ξ₂` | [x] T3 |
| A-exist | Тип `A` ⇒ `𝔄 ≅` одной из A1–A8 | `proposition8_existence` (гипотеза `Theorem5Existence`) | [x] T3 |
| A-type | У всех A1–A8 ядро типа `A` | `proposition8_type` | [x] T3 |
| A-iso | `𝒜₀₄[(α,1,0)]≅𝒜₀₄[(−α,1,0)]`, `𝒜₀₅[(α,β,0)]≅𝒜₀₅[(−α,β,0)]`, `𝒜₀₅[(α,0,β)]≅𝒜₀₅[(−α,0,−β)]`, `𝒜₀₆[(ξ₀,ξ₁,ξ₂)]≅𝒜₀₆[(ξ₀,εξ₁,ε²ξ₂)]` (`ε³=1`), `𝒜₀₇^α[(ξ₀,ξ₁,ξ₂)]≅𝒜₀₇^{ε²α}[(ε³ξ₀,ε²ξ₁,εξ₂)]` (`ε⁴=1`); остальные попарно неизоморфны | `proposition8_isomorphic_iff` (`PropA.Rel`) | [x] T3, без гипотез |

Вспомогательное: `eq_A_of_isomorphic` (модель `A` не изоморфна `N`, `D`, `E`; инвариант
`(xy)z = 0`), `iso_A04…iso_A07`, `coords_A04…coords_A07` (Лемма 6 (D)–(G) в координатах),
`normal_A04…normal_A07`.

Замечания о точности:
1. Корни `p² = ξ₁` (для `𝒜₀₄`, `ξ₁ ≠ 0`) и `p³ = ξ₀` (для `e₁`) берутся как главные ветви `x^(1/n)`.
2. Для `𝒜₀₄[(α,0,1)]` (только `p = 1`) и для `0`, `e₁` отождествлений нет — так и формализовано.
3. Условие `β ≠ 0` у `𝒜₀₅[(α,β,0)]` — поле-доказательство конструктора; в `Rel` оно не участвует.
### 2.3 Case D — **Proposition 9** (`prop:D`, new; зависит от Lem 6(H))

Файл `UnitalAlgebras3/Section2_3.lean`. Список — `inductive PropD` (5 конструкторов),
`PropD.mult Y = withXi E Y.alg.mult Y.xi`.

| Строка | Алгебра | Lean | Статус |
|---|---|---|---|
| D1 | `𝒜₀₈^α[(1,β,γ)]` | `PropD.a08_1 α β γ` | [x] T3 |
| D2 | `𝒜₀₈^α[(0,1,γ)]` | `PropD.a08_01 α γ` | [x] T3 |
| D3 | `𝒜₀₈^α[(0,0,γ)]` | `PropD.a08_00 α γ` | [x] T3 |
| D4 | `𝒜₀₉^α[ξ]`, `ξ` произвольный | `PropD.a09 α ξ₀ ξ₁ ξ₂` | [x] T3 |
| D5 | `𝒜₁₀^{α,β}[ξ]`, `ξ` произвольный | `PropD.a10 α β ξ₀ ξ₁ ξ₂` | [x] T3 |
| D-exist | Тип `D` ⇒ `𝔄 ≅` одной из D1–D5 | `proposition9_existence` (гипотеза `Theorem5Existence`) | [x] T3 |
| D-type | У всех D1–D5 ядро типа `D` | `proposition9_type` | [x] T3 |
| D-iso | `𝒜₁₀^{α,β}[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₁₀^{α,−β}[(−ξ₀,−ξ₁,ξ₂)]`; остальные попарно неизоморфны | `proposition9_isomorphic_iff` (`PropD.Rel`) | [x] T3, без гипотез |

Вспомогательное: `eq_D_of_isomorphic` (модель `D` не изоморфна `N`, `A`, `E`; инвариант — ненулевой
`x` с `x² = 0`), `kernelModel_E_apply`, `iso_A08`, `iso_A10`, `coords_A08/A09/A10` (Лемма 6 (H)
в координатах), `normal_A08/A09/A10`, `withXi_iso_of_eq`.

Замечания о точности: параметр `β` в `𝒜₀₈^α[(1,β,γ)]` — координата `ξ₁`, а не параметр `𝒜₁₀^{α,β}`
(как в статье). Других отождествлений, кроме указанного для `𝒜₁₀`, нет — так и формализовано.
### 2.4 Case E — **Proposition 10** (`prop:E`, new; зависит от Lem 6(I))

Файл `UnitalAlgebras3/Section2_4.lean`.

| Строка | Содержание | Lean | Статус |
|---|---|---|---|
| E1 | Всякая алгебра типа E ≅ `𝒜₁₁^{α,β,γ}[ξ]` | `proposition10_existence` (гипотеза `Theorem5Existence`) | [x] T3 |
| E-type | У всех `𝒜₁₁^{α,β,γ}[ξ]` ядро типа `E` | `proposition10_type` | [x] T3 |
| E-iso | `𝒜₁₁^{α,β,γ}[ξ] ≅ 𝒜₁₁^{α',β',γ'}[ξ']` ⇔ `β'=β` и для некоторого `ε³=1`: `(α',γ',ξ₀',ξ₁',ξ₂') = (ε²α, εγ, ξ₀, ε²ξ₁, εξ₂)` или `(εγ, ε²α, −ξ₀, −εξ₂, −ε²ξ₁)` | `proposition10_isomorphic_iff` | [x] T3, без гипотез |

Вспомогательное: `eq_E_of_isomorphic` (модель `E` не изоморфна `N`, `A`, `D`), `iso_A11_1`,
`iso_A11_2` (два типа изоморфизмов Леммы 6 (I)). Формулировка критерия — дословно статья, с
`ξ = ![ξ₀, ξ₁, ξ₂]`.

### 2.5 The main theorem — **Theorem 11** (`thm:main`, new; зависит от Cor 4, Thm 5, Prop 7–10)

Список (строки таблицы Main Theorem):

| Строка | Имя | `𝒜[ξ]` | Таблица (кроме `e₁eᵢ=eᵢe₁=eᵢ`) | Статус |
|---|---|---|---|---|
| M01 | `A₀₁` | `𝒜₀₁[(0,0,0)]` | все нулевые | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M02 | `A₀₂` | `𝒜₀₁[(1,0,0)]` | `e₂e₃=e₁`, `e₃e₂=−e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M03 | `A₀₃` | `𝒜₀₁[(0,1,0)]` | `e₂e₃=e₂`, `e₃e₂=−e₂` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M04 | `A₀₄` | `𝒜₀₁[(1,1,0)]` | `e₂e₃=e₁+e₂`, `e₃e₂=−e₁−e₂` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M05 | `A₀₅^α` | `𝒜₀₂[(0,α,0)]` | `e₂e₃=αe₂`, `e₃e₂=−αe₂`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M06 | `A₀₆^α` | `𝒜₀₂[(1,α,0)]` | `e₂e₃=e₁+αe₂`, `e₃e₂=−e₁−αe₂`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M07 | `A₀₇^α` | `𝒜₀₂[(α,0,1)]` | `e₂e₃=αe₁+e₃`, `e₃e₂=−αe₁−e₃`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M08 | `A₀₈^α` | `𝒜₀₃[(α,1,0)]` | `e₂e₃=(1+α)e₁+e₂`, `e₃e₂=(1−α)e₁−e₂`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M09 | `A₀₉^{α,β}` | `𝒜₀₃[(α,0,β)]` | `e₂e₃=(1+α)e₁+βe₃`, `e₃e₂=(1−α)e₁−βe₃`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M10 | `A₁₀` | `𝒜₀₄[(0,0,0)]` | `e₂e₂=e₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M11 | `A₁₁` | `𝒜₀₄[(1,0,0)]` | `e₂e₂=e₃`, `e₂e₃=e₁`, `e₃e₂=−e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M12 | `A₁₂^α` | `𝒜₀₄[(α,0,1)]` | `e₂e₂=e₃`, `e₂e₃=αe₁+e₃`, `e₃e₂=−αe₁−e₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M13 | `A₁₃^α` | `𝒜₀₄[(α,1,0)]` | `e₂e₂=e₃`, `e₂e₃=αe₁+e₂`, `e₃e₂=−αe₁−e₂` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M14 | `A₁₄^{α,β}` | `𝒜₀₅[(α,β,0)]` | `e₂e₂=e₁+e₃`, `e₂e₃=αe₁+βe₂`, `e₃e₂=−αe₁−βe₂` (в Prop 8: `β≠0`) | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M15 | `A₁₅^{α,β}` | `𝒜₀₅[(α,0,β)]` | `e₂e₂=e₁+e₃`, `e₂e₃=αe₁+βe₃`, `e₃e₂=−αe₁−βe₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M16 | `A₁₆^{ξ₁,ξ₂,ξ₃}` | `𝒜₀₆[(ξ₁,ξ₂,ξ₃)]` | `e₂e₂=e₃`, `e₂e₃=(1+ξ₁)e₁+ξ₂e₂+ξ₃e₃`, `e₃e₂=(1−ξ₁)e₁−ξ₂e₂−ξ₃e₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M17 | `A₁₇^{α,ξ₁,ξ₂,ξ₃}` | `𝒜₀₇^α[(ξ₁,ξ₂,ξ₃)]` | `e₂e₂=αe₁+e₃`, `e₂e₃=ξ₁e₁+ξ₂e₂+ξ₃e₃`, `e₃e₂=−(…)`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M18 | `A₁₈^{α,β,γ}` | `𝒜₀₈^α[(1,β,γ)]` | `e₂e₂=αe₁+e₂`, `e₂e₃=e₁+βe₂+γe₃`, `e₃e₂=−e₁−βe₂−γe₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M19 | `A₁₉^{α,β}` | `𝒜₀₈^α[(0,1,β)]` | `e₂e₂=αe₁+e₂`, `e₂e₃=e₂+βe₃`, `e₃e₂=−e₂−βe₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M20 | `A₂₀^{α,β}` | `𝒜₀₈^α[(0,0,β)]` | `e₂e₂=αe₁+e₂`, `e₂e₃=βe₃`, `e₃e₂=−βe₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M21 | `A₂₁^{α,ξ₁,ξ₂,ξ₃}` | `𝒜₀₉^α[(ξ₁,ξ₂,ξ₃)]` | `e₂e₂=αe₁+e₂`, `e₂e₃=(1+ξ₁)e₁+ξ₂e₂+ξ₃e₃`, `e₃e₂=(1−ξ₁)e₁−ξ₂e₂−ξ₃e₃` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M22 | `A₂₂^{α,β,ξ₁,ξ₂,ξ₃}` | `𝒜₁₀^{α,β}[(ξ₁,ξ₂,ξ₃)]` | `e₂e₂=αe₁+e₂`, `e₂e₃=(β+ξ₁)e₁+ξ₂e₂+ξ₃e₃`, `e₃e₂=(β−ξ₁)e₁−ξ₂e₂−ξ₃e₃`, `e₃e₃=e₁` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |
| M23 | `A₂₃^{α,β,γ,ξ₁,ξ₂,ξ₃}` | `𝒜₁₁^{α,β,γ}[(ξ₁,ξ₂,ξ₃)]` | `e₂e₂=αe₁+e₃`, `e₂e₃=(β+ξ₁)e₁+ξ₂e₂+ξ₃e₃`, `e₃e₂=(β−ξ₁)e₁−ξ₂e₂−ξ₃e₃`, `e₃e₃=γe₁+e₂` | [x] T3 (`MainAlg`, `mult_eq_tbl`) |

Таблица отождествлений (две алгебры списка изоморфны ⇔ совпадают или связаны строкой):

| Строка | Алгебры | Отождествление | Статус |
|---|---|---|---|
| J1 | `A₀₅^α, A₀₆^α, A₀₇^α, A₁₃^α` | `α ∼ −α` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J2 | `A₀₉^{α,β}` | `(α,β) ∼ (±α,±β)` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J3 | `A₁₄^{α,β}` | `(α,β) ∼ (−α,β)` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J4 | `A₁₅^{α,β}` | `(α,β) ∼ (−α,−β)` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J5 | `A₁₆^{ξ₁,ξ₂,ξ₃}` | `(ξ₁,ξ₂,ξ₃) ∼ (ξ₁,εξ₂,ε²ξ₃)`, `ε³=1` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J6 | `A₁₇^{α,ξ₁,ξ₂,ξ₃}` | `(α,ξ₁,ξ₂,ξ₃) ∼ (ε²α,ε³ξ₁,ε²ξ₂,εξ₃)`, `ε⁴=1` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J7 | `A₂₂^{α,β,ξ₁,ξ₂,ξ₃}` | `(β,ξ₁,ξ₂,ξ₃) ∼ (−β,−ξ₁,−ξ₂,ξ₃)` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |
| J8 | `A₂₃^{α,β,γ,ξ₁,ξ₂,ξ₃}` | `(α,γ,ξ₁,ξ₂,ξ₃) ∼ (ε²α,εγ,ξ₁,ε²ξ₂,εξ₃)` и `∼ (εγ,ε²α,−ξ₁,−εξ₃,−ε²ξ₂)`, `ε³=1` | [x] T3 (`MainAlg.Rel`, `mainTheorem_isomorphic_iff`) |

Файл `UnitalAlgebras3/Section2_5.lean`.

| Пункт | Lean | Статус |
|---|---|---|
| Thm 11, существование (`𝔄 ≅` одной из `A₀₁–A₂₃`) | `mainTheorem_existence` (гипотеза `Theorem5Existence`) | [x] T3 |
| Thm 11, третий столбец (таблицы умножения) | `MainAlg.mult_eq_tbl` | [x] T3 |
| Thm 11, изоморфизмы ⇔ совпадение или отождествление J1–J8 | `mainTheorem_isomorphic_iff` | [x] T3, без гипотез |
| Thm 11 целиком | `mainTheorem` | [x] T3 |

Замечания о точности Thm 11:
1. В таблице статьи у `A₁₄^{α,β} = 𝒜₀₅[(α,β,0)]` нет условия `β ≠ 0`. Но при `β = 0` получается ровно
   `A₁₅^{α,0} = 𝒜₀₅[(α,0,0)]` (`mainTheorem_A14_zero`, `rfl`), и утверждение «изоморфны ⇔ совпадают или
   связаны одним отождествлением» буквально неверно: `A₁₄^{α,0} ≅ A₁₅^{−α,0}`, но эти элементы списка
   не совпадают и не связаны одной строкой таблицы. В Lean взято `β ≠ 0`, как в Предложении 8.
   **Неточность статьи (I).**
2. «Совпадают» формализовано как равенство параметров; для `ε`-отождествлений `ε = 1` даёт совпадение.

Замечания:

| № | Label | Содержание | Lean | Статус |
|---|---|---|---|---|
| Rem 12 | – | 12 структурных констант; группа отображений, фиксирующих `e₁`, имеет размерность 6; согласуется с 6 параметрами | `remark12_multEquiv`, `remark12_finrank_mult` (= 12), `remark12_mapEquiv`, `remark12_finrank_maps` (= 6), `remark12_groupEquiv`, `remark12_isOpen`, `remark12_dense`, `remark12_count`, `remark12_family_injective`, `remark12_class_card` | [x] T3 (прочтение: группа ≅ открытое плотное `{det≠0} ⊂ ℂ⁶`; `A₂₃` инъективно параметризовано `ℂ⁶`, класс пересекает его ≤ 6 раз) |
| Rem 13a | `rem:D4` | `μ_V(x,y)=μ_B(x,y)−a(x)y−a(y)x`, `a(x)=⅙(tr L_x+tr R_x)` ([EK, Rem 5]) | `mu_unitization` (для любой унитальной алгебры) | [x] T3 (доказано, не гипотеза) |
| Rem 13b | `rem:D4` | Таблица `D₄(α,β)♯` | `D4sharp` | [x] определение |
| Rem 13c | `rem:D4` | Коммутативная часть `D₄(½,½)♯`; `½[e₂,e₃] = ½((1−2α)e₂+(2β−1)e₃)` | `remark13_symm`, `remark13_bracket` | [x] T3 |
| Rem 13d | `rem:D4` | `D₄(α,β)♯ ≅ 𝒜₁₀^{−1/4,1/2}[(α−β, 2β−1, ½−α)]` в базисе `e₁, ½e₁−e₃, e₁−2e₂` | `remark13_iso` (`D4map_isIso`) | [x] T3 |
| Rem 13e | `rem:D4` | Ядро `D₄(α,β)♯` типа `D` | `remark13_type` | [x] T3 |
| Rem 13f | `rem:D4` | `D₄(α,β)♯` попарно неизоморфны | `remark13_pairwise` | [x] T3 |
| Rem 13g | `rem:D4` | `D₄(½,½)♯ ≅ 𝒜₁₀^{−1/4,1/2}` | `remark13_half` | [x] T3 |
| Rem 13h | `rem:D4` | Утверждения о списке [Volkov2019] (пропущено `D₄`, дубликат `E₃(α,β,−1)`) | `D4_not_in_list`, `E3_duplicate`, `KV_theorem3_uniqueness_fails` (`Volkov.lean`) | [x] T3 (таблицы списка `F` переписаны из [Volkov2019] вручную) |

---

## 3. Corollaries: varieties, simple algebras, idempotents

### 3.1 Varieties of algebras

Ненумерованные определения (`(x,y,z) = (xy)z − x(yz)`):

| ID | Многообразие | Тождество | Статус |
|---|---|---|---|
| V(a) | associative | `(x,y,z)=0` | [x] T3 (`assoc`, `IsAssociative`) |
| V(b) | assosymmetric / semi-alternative | `(x,y,z)=(y,x,z)=(x,z,y)` / `(x,y,z)=(y,z,x)` | [x] T3 (`IsAssosymmetric`, `IsSemiAlternative`) |
| V(c) | left-symmetric (pre-Lie) | `(x,y,z)=(y,x,z)` | [x] T3 (`IsLeftSymmetric`) |
| V(d) | antiflexible | `(x,y,z)=(z,y,x)` | [x] T3 (`IsAntiflexible`) |
| V(e) | flexible / noncommutative Jordan | `(x,y,x)=0` / flexible и `(x²y)x=x²(yx)`; факт [pop]: flexible ⇒ (NJ ⇔ `𝔄⁺` йорданова) | [x] T3 (`IsFlexible`, `IsNoncommJordan`, `JordanIdentity`, `IsJordan`); факт [pop] в общем виде — `popov_general` (`General.lean`); NJ ⊂ PA в общем виде — `IsNoncommJordan.isPowerAssociative` |
| V(f) | power-associative / third-power-associative | каждый элемент порождает ассоциативную подалгебру / `x²x=xx²` | [x] T3 (`genSubalg`, `IsPowerAssociative`, `IsThirdPowerAssociative`) |
| V(g) | Jordan-admissible | `𝔄⁺` йорданова | [x] T3 (`IsJordanAdmissible`) |
| V-inc | Включения: assoc ⊂ assosym ⊂ left-sym, antiflex; assoc ⊂ NJ ⊂ flex ⊂ 3-PA; assoc ⊂ NJ ⊂ PA ⊂ J-adm (последнее — для 3-мерных унитальных, Cor 18) | | [x] T3: общие (`IsAssociative.isAssosymmetric`, `IsAssosymmetric.isLeftSymmetric/.isAntiflexible`, `IsAssociative.isNoncommJordan`, `IsFlexible.isThirdPowerAssociative`, `IsAssociative.isPowerAssociative`); NJ ⊂ PA и PA ⊂ J-adm — для `𝒜[ξ]` (`IsNoncommJordan.isPowerAssociative_withXi`, `IsPowerAssociative.isJordanAdmissible_withXi`) |
| V-ω | `[x,y] = 2ω(x,y)ξ`, `ω(x,y) = x₁y₂ − x₂y₁` | следствие Lem 2 | [x] T3 (`bracket_withXi`, §1.1) |

Определения и следствия — файл `UnitalAlgebras3/Section3_1.lean`. Таблицы V1–V3 — файл `UnitalAlgebras3/Section3_1Tables.lean`: каждая записана как функция `table1`, `table2`, `table3 : MainAlg → Row` (строка статьи = строка Lean), теоремы `table1_correct`, `table2_correct`, `table3_correct` доказывают все клетки при всех значениях параметров. Клетки «Cor 16» строки `A₂₃` записаны как `cor16LS`, `cor16AF`: (***) или изоморфизм с алгеброй типа `A₂₃` из списка Следствия 16 (B), (C). В `A₁₄` используется условие `β ≠ 0` из Главной теоремы.

**Таблица V1** (assoc ⊂ assosym ⊂ left-sym, antiflex). Колонки: assoc | assosym | left-sym | antiflex.

| Строка | Алгебра | assoc | assosym | left-sym | antiflex | Статус |
|---|---|---|---|---|---|---|
| V1.01 | `A₀₁` | yes | yes | yes | yes | [x] T3 (`table1_correct`, строка `.a01`) |
| V1.02 | `A₀₂` | no | no | no | yes | [x] T3 (`table1_correct`, строка `.a02`) |
| V1.03 | `A₀₃` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a03`) |
| V1.04 | `A₀₄` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a04`) |
| V1.05 | `A₀₅^α` | iff α²=1 | iff α²=1 | iff α²=1 | iff α²=1 | [x] T3 (`table1_correct`, строка `.a05`) |
| V1.06 | `A₀₆^α` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a06`) |
| V1.07 | `A₀₇^α` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a07`) |
| V1.08 | `A₀₈^α` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a08`) |
| V1.09 | `A₀₉^{α,β}` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a09`) |
| V1.10 | `A₁₀` | yes | yes | yes | yes | [x] T3 (`table1_correct`, строка `.a10`) |
| V1.11 | `A₁₁` | no | no | no | yes | [x] T3 (`table1_correct`, строка `.a11`) |
| V1.12 | `A₁₂^α` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a12`) |
| V1.13 | `A₁₃^α` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a13`) |
| V1.14 | `A₁₄^{α,β}` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a14`) |
| V1.15 | `A₁₅^{α,β}` | no | (*) | (*) | (*) | [x] T3 (`table1_correct`, строка `.a15`) |
| V1.16 | `A₁₆` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a16`) |
| V1.17 | `A₁₇` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a17`) |
| V1.18 | `A₁₈^{α,β,γ}` | no | no | no | iff α=β=γ=0 | [x] T3 (`table1_correct`, строка `.a18`) |
| V1.19 | `A₁₉^{α,β}` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a19`) |
| V1.20 | `A₂₀^{α,β}` | iff α=β=0 | iff α=β=0 | iff α=β²+β | iff α=β² | [x] T3 (`table1_correct`, строка `.a20`) |
| V1.21 | `A₂₁` | no | no | no | no | [x] T3 (`table1_correct`, строка `.a21`) |
| V1.22 | `A₂₂` | no | no | no | (**) | [x] T3 (`table1_correct`, строка `.a22`) |
| V1.23 | `A₂₃` | (***) | (***) | Cor 16 | Cor 16 | [x] T3 (`table1_correct`, строка `.a23`) |

**Таблица V2** (assoc ⊂ NJ ⊂ flexible ⊂ 3-PA).

| Строка | Алгебра | assoc | NJ | flexible | 3-PA | Статус |
|---|---|---|---|---|---|---|
| V2.01 | `A₀₁` | yes | yes | yes | yes | [x] T3 (`table2_correct`, строка `.a01`) |
| V2.02 | `A₀₂` | no | no | no | yes | [x] T3 (`table2_correct`, строка `.a02`) |
| V2.03 | `A₀₃` | no | yes | yes | yes | [x] T3 (`table2_correct`, строка `.a03`) |
| V2.04 | `A₀₄` | no | no | no | yes | [x] T3 (`table2_correct`, строка `.a04`) |
| V2.05 | `A₀₅^α` | iff α²=1 | yes | yes | yes | [x] T3 (`table2_correct`, строка `.a05`) |
| V2.06 | `A₀₆^α` | no | no | no | yes | [x] T3 (`table2_correct`, строка `.a06`) |
| V2.07 | `A₀₇^α` | no | no | no | yes | [x] T3 (`table2_correct`, строка `.a07`) |
| V2.08 | `A₀₈^α` | no | no | no | yes | [x] T3 (`table2_correct`, строка `.a08`) |
| V2.09 | `A₀₉^{α,β}` | no | iff α=β=0 | iff α=β=0 | yes | [x] T3 (`table2_correct`, строка `.a09`) |
| V2.10 | `A₁₀` | yes | yes | yes | yes | [x] T3 (`table2_correct`, строка `.a10`) |
| V2.11 | `A₁₁` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a11`) |
| V2.12 | `A₁₂^α` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a12`) |
| V2.13 | `A₁₃^α` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a13`) |
| V2.14 | `A₁₄^{α,β}` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a14`) |
| V2.15 | `A₁₅^{α,β}` | no | no | iff α=β=0 | iff α=β=0 | [x] T3 (`table2_correct`, строка `.a15`) |
| V2.16 | `A₁₆` | no | no | iff ξ=0 | iff ξ=0 | [x] T3 (`table2_correct`, строка `.a16`) |
| V2.17 | `A₁₇` | no | no | iff ξ=0 | iff ξ=0 | [x] T3 (`table2_correct`, строка `.a17`) |
| V2.18 | `A₁₈^{α,β,γ}` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a18`) |
| V2.19 | `A₁₉^{α,β}` | no | no | no | no | [x] T3 (`table2_correct`, строка `.a19`) |
| V2.20 | `A₂₀^{α,β}` | iff α=β=0 | iff α=β=0 | iff β=0 | iff β=0 | [x] T3 (`table2_correct`, строка `.a20`) |
| V2.21 | `A₂₁` | no | no | iff ξ=0 | iff ξ=0 | [x] T3 (`table2_correct`, строка `.a21`) |
| V2.22 | `A₂₂` | no | no | iff ξ=0 | iff ξ=0 | [x] T3 (`table2_correct`, строка `.a22`) |
| V2.23 | `A₂₃` | (***) | (***) | iff ξ=0 | iff ξ=0 | [x] T3 (`table2_correct`, строка `.a23`) |

**Таблица V3** (assoc ⊂ NJ ⊂ PA ⊂ Jordan-admissible).

| Строка | Алгебра | assoc | NJ | PA | J-adm | Статус |
|---|---|---|---|---|---|---|
| V3.01 | `A₀₁` | yes | yes | yes | yes | [x] T3 (`table3_correct`, строка `.a01`) |
| V3.02 | `A₀₂` | no | no | yes | yes | [x] T3 (`table3_correct`, строка `.a02`) |
| V3.03 | `A₀₃` | no | yes | yes | yes | [x] T3 (`table3_correct`, строка `.a03`) |
| V3.04 | `A₀₄` | no | no | yes | yes | [x] T3 (`table3_correct`, строка `.a04`) |
| V3.05 | `A₀₅^α` | iff α²=1 | yes | yes | yes | [x] T3 (`table3_correct`, строка `.a05`) |
| V3.06 | `A₀₆^α` | no | no | yes | yes | [x] T3 (`table3_correct`, строка `.a06`) |
| V3.07 | `A₀₇^α` | no | no | yes | yes | [x] T3 (`table3_correct`, строка `.a07`) |
| V3.08 | `A₀₈^α` | no | no | yes | yes | [x] T3 (`table3_correct`, строка `.a08`) |
| V3.09 | `A₀₉^{α,β}` | no | iff α=β=0 | yes | yes | [x] T3 (`table3_correct`, строка `.a09`) |
| V3.10 | `A₁₀` | yes | yes | yes | yes | [x] T3 (`table3_correct`, строка `.a10`) |
| V3.11 | `A₁₁` | no | no | no | yes | [x] T3 (`table3_correct`, строка `.a11`) |
| V3.12 | `A₁₂^α` | no | no | no | yes | [x] T3 (`table3_correct`, строка `.a12`) |
| V3.13 | `A₁₃^α` | no | no | no | yes | [x] T3 (`table3_correct`, строка `.a13`) |
| V3.14 | `A₁₄^{α,β}` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a14`) |
| V3.15 | `A₁₅^{α,β}` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a15`) |
| V3.16 | `A₁₆` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a16`) |
| V3.17 | `A₁₇` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a17`) |
| V3.18 | `A₁₈^{α,β,γ}` | no | no | no | iff α=0 | [x] T3 (`table3_correct`, строка `.a18`) |
| V3.19 | `A₁₉^{α,β}` | no | no | no | iff α=0 | [x] T3 (`table3_correct`, строка `.a19`) |
| V3.20 | `A₂₀^{α,β}` | iff α=β=0 | iff α=β=0 | iff α=β=0 | iff α=0 | [x] T3 (`table3_correct`, строка `.a20`) |
| V3.21 | `A₂₁` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a21`) |
| V3.22 | `A₂₂` | no | no | no | no | [x] T3 (`table3_correct`, строка `.a22`) |
| V3.23 | `A₂₃` | (***) | (***) | (***) | (****) | [x] T3 (`table3_correct`, строка `.a23`) |

Сноски к таблицам: (*) `α=0, β=±1`; (**) `(α,β,ξ₁,ξ₂,ξ₃)=(0,0,0,±1,0)`;
(***) `(α,β,γ,ξ₁,ξ₂,ξ₃)=(0,1,0,0,0,0)`; (****) `(α,β,γ)=(0,1,0)`; «ξ=0» означает `ξ₁=ξ₂=ξ₃=0`.

Нумерованные утверждения §3.1:

| № | Label | Вид | Содержание | Зависит от | Статус |
|---|---|---|---|---|---|
| Lem 14 | `lem:basic` | lemma, new | (A) `(x,y,x) = x∘[x,y] − [x, x∘y]`; (B) `(x,x,x) = 2ω(x∘x,x)ξ` | Lem 2, V-ω | [x] T3 (`lemma14_A`, `lemma14_A_general` — верно в любой алгебре, `lemma14_B`) |
| Cor 15 | `cor:assoc` | corollary, new | Ассоциативные: `A₀₁≅ℂ[x,y]/(x,y)²`, `A₁₀≅ℂ[x]/(x³)`, `A₂₀^{0,0}≅ℂ×ℂ[x]/(x²)`, `A₂₃^{0,1,0,0,0,0}≅ℂ³`, `A₀₅^1≅T₂`; всякая некоммутативная ассоциативная ≅ `T₂`. Явный изоморфизм `A₀₅^{−1}→T₂` | Thm 11, прямой расчёт | [x] T3 (`corollary15`, `corollary15_list`, `corollary15_noncomm`, `corollary15_models`, `corollary15_T2_explicit`; гипотеза `Theorem5Existence`) |
| Cor 16(A) | `cor:LS` | corollary, new | assosymmetric ⇔ semi-alternative ⇔ ассоциативна или ≅ `A₁₅^{0,1}` | Thm 11, расчёт | [x] T3 (`corollary16_A`, `corollary16_A_list`) |
| Cor 16(B) | `cor:LS` | | Неассоциативные left-symmetric: `A₁₅^{0,1}`, `A₂₀^{β²+β,β}` (β≠0), `A₂₃^{45/16,25/16,45/16,0,−3/4,3/4}` | | [x] T3 (`corollary16_B`, с точностью до изоморфизма) |
| Cor 16(C) | `cor:LS` | | Неассоциативные antiflexible: `A₀₂`, `A₁₁`, `A₁₅^{0,1}`, `A₁₈^{0,0,0}`, `A₂₀^{β²,β}` (β≠0), `A₂₂^{0,0,0,1,0}`, `A₂₃^{0,1,0,ξ₁≠0,0,0}`, `A₂₃^{t²,1−t²,t²,t,t,t}` (t≠0) | | [x] T3 (`corollary16_C`, с точностью до изоморфизма) |
| Cor 16 pf(a) | | | Условия left-sym для общих `𝒜[ξ]` (по типам, вкл. систему для `𝒜₁₁`: `ξ₀=0`, `ξ₁=−4/3ξ₂²`, `64ξ₂⁴=27ξ₂`, `α=5ξ₂²`, `β=1+4/3ξ₂³`, `γ=15/4ξ₂`) | расчёт | [x] T3 (`lsCond`, `isLeftSymmetric_iff`) |
| Cor 16 pf(b) | | | assosym ⇔ алгебра и её противоположная left-sym; `𝒜[ξ]^op = 𝒜[−ξ]` | | [x] T3 (`assosymCond`, `isAssosymmetric_iff`, `isSemiAlternative_iff` — прямой расчёт, не через `𝒜[−ξ]`) |
| Cor 16 pf(c) | | | Условия antiflex для общих `𝒜[ξ]` (вкл. систему для `𝒜₁₁`) | расчёт | [x] T3 (`afCond`, `isAntiflexible_iff`) |
| Cor 17(A) | `cor:flex` | corollary, new | flexible ⇔ коммутативна или ≅ `A₀₃` или `A₀₅^α` | Lem 14(A), [EK, Lem 3] | [x] T3 (`corollary17_A`; `flexCond`, `isFlexible_iff` — прямой расчёт вместо [EK, Lem 3]) |
| Cor 17(B) | `cor:flex` | | NJ ⇔ flexible и `𝔄⁺` йорданова; список NJ: `A₀₁, A₀₃, A₀₅^α, A₀₉^{0,0}, A₁₀, A₂₀^{0,0}, A₂₃^{0,1,0,0,0,0}`; некоммутативные: `A₀₃`, `A₀₅^α` (α≠0) | [pop], [EK, Cor 14] | [x] T3 (`corollary17_B`, `corollary17_B_list`, `corollary17_B_noncomm`) |
| Cor 18(A) | `cor:PA` | corollary, new | 3-PA ⇔ `ξ=0` или ядро типа N | Lem 14(B), Cor 17 | [x] T3 (`corollary18_A`) |
| Cor 18(B) | `cor:PA` | | PA ⇔ ядро типа N, или `ξ=0` и `𝒜` йорданова | [EK, Cor 14] | [x] T3 (`corollary18_B`; [EK, Cor 14] доказано: `isJordan_iff`, `ek_corollary14`) |
| Cor 18(C) | `cor:PA` | | J-adm ⇔ `𝒜 ∈ {𝒜₀₁, 𝒜₀₂, 𝒜₀₃, 𝒜₀₄, 𝒜₀₈^0, 𝒜₁₁^{0,1,0}}` | cited [EK, Cor 14] | [x] T3 (`corollary18_C`, без гипотез) |

### 3.2 Simple algebras and algebras generated by idempotents

Файл `UnitalAlgebras3/Section3_2.lean`. Гипотез нет: список одномерных идеалов и характеров и случай `ξ=0`, взятые в статье из [EK, Cor 16], доказаны прямо. Для `𝒜₁₁` одномерные идеалы описаны для всех `ε³=1` (`β=1−αε`, `γ=αε²`, `u=ε²e₁+εe₂+e₃`); в статье указан представитель `ε=1`.

Ненумерованные определения:

| ID | Содержание | Статус |
|---|---|---|
| S-def1 | Характер `χ: 𝒜 → ℂ` — унитальный гомоморфизм, задаётся `(p,q) = (χ(e₂), χ(e₃))` | [x] T3 (`IsCharacter`; определяется парой `(p,q)`: `IsCharacter.eq_charMap`) |
| S-def2 | Алгебра порождена идемпотентами, если совпадает с подалгеброй, порождённой идемпотентами | [x] T3 (`idempotents`, `genIdempotents`, `IsGeneratedByIdempotents`; также `IsIdeal`, `IsSimple`) |

**Таблица S** (simple | generated by idempotents):

| Строка | Алгебра | simple | gen. by idempotents | Статус |
|---|---|---|---|---|
| S.01 | `A₀₁` | no | no | [x] T3 (`table4_correct`, строка `.a01`) |
| S.02 | `A₀₂` | yes | no | [x] T3 (`table4_correct`, строка `.a02`) |
| S.03 | `A₀₃` | no | no | [x] T3 (`table4_correct`, строка `.a03`) |
| S.04 | `A₀₄` | yes | no | [x] T3 (`table4_correct`, строка `.a04`) |
| S.05 | `A₀₅^α` | no | yes | [x] T3 (`table4_correct`, строка `.a05`) |
| S.06 | `A₀₆^α` | yes | yes | [x] T3 (`table4_correct`, строка `.a06`) |
| S.07 | `A₀₇^α` | iff α²≠1 | yes | [x] T3 (`table4_correct`, строка `.a07`) |
| S.08 | `A₀₈^α` | yes | yes | [x] T3 (`table4_correct`, строка `.a08`) |
| S.09 | `A₀₉^{α,β}` | yes | yes | [x] T3 (`table4_correct`, строка `.a09`) |
| S.10 | `A₁₀` | no | no | [x] T3 (`table4_correct`, строка `.a10`) |
| S.11 | `A₁₁` | yes | no | [x] T3 (`table4_correct`, строка `.a11`) |
| S.12 | `A₁₂^α` | iff α≠0 | no | [x] T3 (`table4_correct`, строка `.a12`) |
| S.13 | `A₁₃^α` | iff α≠0 | no | [x] T3 (`table4_correct`, строка `.a13`) |
| S.14 | `A₁₄^{α,β}` | iff α≠±β | no | [x] T3 (`table4_correct`, строка `.a14`) |
| S.15 | `A₁₅^{α,β}` | iff α≠0 | no | [x] T3 (`table4_correct`, строка `.a15`) |
| S.16 | `A₁₆` | yes | no | [x] T3 (`table4_correct`, строка `.a16`) |
| S.17 | `A₁₇^{α,ξ₁,ξ₂,ξ₃}` | iff α²≠1 или ξ₁≠αξ₃ | no | [x] T3 (`table4_correct`, строка `.a17`) |
| S.18 | `A₁₈^{α,β,γ}` | iff αβ²−β−1≠0 | no | [x] T3 (`table4_correct`, строка `.a18`) |
| S.19 | `A₁₉^{α,β}` | iff α≠0 | no | [x] T3 (`table4_correct`, строка `.a19`) |
| S.20 | `A₂₀^{α,β}` | no | no | [x] T3 (`table4_correct`, строка `.a20`) |
| S.21 | `A₂₁` | yes | no | [x] T3 (`table4_correct`, строка `.a21`) |
| S.22 | `A₂₂` | Thm 20(A) | iff α≠−1/4 | [x] T3 (`table4_correct`, строка `.a22`) |
| S.23 | `A₂₃` | Thm 20(B) | Thm 21 | [x] T3 (`table4_correct`, строка `.a23`) |

Нумерованные утверждения §3.2:

| № | Label | Вид | Содержание | Зависит от | Статус |
|---|---|---|---|---|---|
| Lem 19(A) | `lem:ideal` | lemma, new | Идемпотенты `𝒜[ξ]` = идемпотенты `𝒜` | `xx = x∘x` | [x] T3 (`lemma19_A`, для любой коммутативной `𝒜`) |
| Lem 19(B) | `lem:ideal` | | `I` — идеал `𝔄` ⇔ `I` — идеал `𝒜` и `[𝔄,I] ⊆ I` | | [x] T3 (`lemma19_B`, для любой коммутативной `𝒜`) |
| Thm 20 | `thm:simple` | theorem, new | `𝒜[ξ]` проста ⇔ нет характера `χ` с `χ(ξ)=0`; колонка «simple» верна | Lem 19, [EK, Cor 16] | [x] T3 (`theorem20`, `theorem20'`; колонка — `table4_simple`; случай `ξ=0` доказан, [EK, Cor 16] не используется) |
| Thm 20(A) | | | `A₂₂` не проста ⇔ `α=β²−σβ` и `ξ₁+σβξ₂+σξ₃=0` для некоторого `σ=±1` | | [x] T3 (`theorem20_A`) |
| Thm 20(B) | | | `A₂₃` не проста ⇔ ∃ `p,q`: `α=p²−q`, `β=pq`, `γ=q²−p`, `ξ₁+pξ₂+qξ₃=0` | | [x] T3 (`theorem20_B`) |
| Thm 20 pf | | cited | Список одномерных идеалов и характеров алгебр Thm 5 (из доказательства [EK, Cor 16]) | cited | [x] T3 (доказано: идеалы — `idealList`, `span_singleton_isIdeal_iff`; характеры — `charList`, `isCharacter_charMap_iff`; `exists_charList_of_idealList`) |
| Thm 21 | `thm:idemp` | theorem, new | порождена идемпотентами ⇔ идемпотенты порождают линейно `𝔄` ⇔ `𝒜` порождена идемпотентами; список: `A₀₅^α, A₀₆^α, A₀₇^α, A₀₈^α, A₀₉^{α,β}, A₂₂` (α≠−1/4), `A₂₃` при `(β,γ) ≠ ((4αε²−1)/8, αε)` для всех `ε³=1` | Lem 19(A), Thm 11 | [x] T3 (`theorem21_i`, `theorem21_ii`) |
| Thm 21 pf(a–e) | | | Идемпотенты по типам: (a) `𝒜₀₁, 𝒜₀₄, 𝒜₀₅, 𝒜₀₆` — нет нетривиальных; (b) `𝒜₀₂`, `𝒜₀₃`; (c) `𝒜₀₇^α`; (d) `𝒜₀₈–𝒜₁₀`: `t²(1+4α)=1`; (e) `𝒜₁₁`: `t²(1+4φ_ε)=1`, `φ_ε=αε²+2β+γε` | расчёт | [x] T3 (`idemList`, `mem_idempotents_iff`; условие — `genCond`, `spanIdempotents_eq_top_iff`) |

---

## Зависимости (цепочка главной теоремы)

```
Def 1, 1.0a ─► Lem 2 ─┐
1.0b ────────► Lem 3 ─┼─► Cor 4 ─┐
Thm 5 (cited [EK]) ───┘          │
[EK Lem 1, 3, 4] ─► Lem 6 ───────┼─► Prop 7 (N), Prop 8 (A), Prop 9 (D), Prop 10 (E) ─► Thm 11
                                 └──────────────────────────────────────────────────────┘
Thm 11 ─► Cor 15, 16, 17, 18 (+ Lem 14, [pop], [EK Cor 14])
Thm 11 ─► Thm 20 (+ Lem 19, [EK Cor 16]),  Thm 21 (+ Lem 19(A))
Thm 11 ─► Rem 13
```

## Внешние зависимости (все доказаны в Lean)

| Ссылка | Где используется |
|---|---|
| [EK, Theorem 11] (= Thm 5) | Cor 4, Thm 11 — **доказано в Lean** (`theorem5Existence`) |
| [EK, Lemma 1], [EK, Lemma 3], [EK, Lemma 4], [EK, Prop 6–10] | 1.2d, Lem 6, Cor 17(A) — **доказано в Lean** (`theorem5_iso_kernel_phi`, `ekLemma3`, `lemma6_*`) |
| [EK, Proposition 8] | 1.3a |
| [EK, Remark 5] | Rem 13 |
| [EK, Corollary 14] | Cor 17(B), Cor 18(B, C) — **доказано в Lean** для 3-мерных коммутативных `𝒜` из Теоремы 5 (`isJordan_iff`, `ek_corollary14`), гипотеза не нужна |
| [EK, Corollary 16] | Thm 20 — **доказано в Lean** (`theorem20`, `span_singleton_isIdeal_iff`, `isCharacter_charMap_iff`), гипотеза не нужна |
| [pop] (flexible: NJ ⇔ `𝔄⁺` йорданова) | V(e), Cor 17(B) — **доказано в Lean в общем виде** (`popov_general`) |
| [Volkov2019, Thm 3, Lemma 7] | сноска во введении, Rem 13 — список `F` перенесён в Lean (`VAlg`), утверждения доказаны (`Volkov.lean`) |

## Окружение

- Lean 4.36.0, Lake 5.0.0 (elan 4.5.0); Mathlib тег `v4.36.0`
  (коммит `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, см. `lake-manifest.json`); кэш получен `lake exe cache get`.
- git: MinGit 2.56.1 (установлен через winget, нужен lake для зависимостей).
- Замечание: `import Mathlib` целиком на этой машине грузится долго (первая сборка ≈ 11 мин,
  повторная ≈ 3 мин). При формализации лучше импортировать только нужные модули Mathlib.

## Журнал сборок

| Дата | Команда | Результат |
|---|---|---|
| 2026-12-13 | `lake build` (первая) | успешно, 18254 jobs; 2 предупреждения линтера (короткий copyright-заголовок; `module` system) |
| 2026-12-13 | `lake build` (повторная) | успешно, exit 0, ≈ 184 с |
| 2026-12-13 | `lake build` (+ `Section1_1`) | успешно, 18256 jobs, ошибок нет; предупреждения только стилевых линтеров (заголовок, длина строки 14, «flexible simp» в строке 380) |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom` | в `.lean`-файлах проекта нет (одно совпадение — слово «axiom» в комментарии) |
| 2026-12-13 | `lake env lean Audit/Section1_1Axioms.lean` | 87/87 объявлений: `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | повторная проверка: `lake build`, поиск, `#print axioms` | сборка exit 0; `sorry`/`admit`/`axiom` нет; 87/87 стандартные аксиомы; аудит покрывает все 87 объявлений файла |
| 2026-12-13 | `lake build` (+ `Section1_2`) | успешно, 18258 jobs, ошибок нет; предупреждения только стилевые (заголовок, 5 строк длиннее 100) |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section1_2Axioms.lean` | 39 объявлений: 38 — `[propext, Classical.choice, Quot.sound]`, `KernelType` — без аксиом |
| 2026-12-13 | `lake build` (+ `Section1_3`) | успешно, 18260 jobs, ошибок нет; предупреждения только стилевые (flexible `simp`, `show`, неиспользуемые тактики) |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section1_3Axioms.lean` | 60/60 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section2_1`) | успешно, 18262 jobs, ошибок нет; `Section2_1.lean` без предупреждений |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section2_1Axioms.lean` (и повтор `Section1_3`) | 30/30 и 61/61 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section2_2`) | успешно, 18264 jobs, ошибок нет; предупреждения только стилевые |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section2_2Axioms.lean` | 32/32 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section2_3`) | успешно, 18266 jobs, ошибок нет; предупреждения только стилевые |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section2_3Axioms.lean` | 25/25 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section2_4`) | успешно, 18268 jobs, ошибок нет; в `Section2_4` только линтер заголовка |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section2_4Axioms.lean` | 6/6 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section2_5`) | успешно, 18270 jobs, ошибок нет; в `Section2_5` только линтер заголовка |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (единственное совпадение — комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section2_5Axioms.lean` | 52/52 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-13 | `lake build` (+ `Section3_1`) | успешно, 18272 jobs, ошибок нет |
| 2026-12-13 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (только комментарий в `Section1_1.lean:34`) |
| 2026-12-13 | `lake env lean Audit/Section3_1Axioms.lean` | 112/112 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-14 | `lake build` (+ `Section3_1Tables`) | успешно, 18274 jobs, ошибок нет |
| 2026-12-14 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (только комментарий в `Section1_1.lean:34`) |
| 2026-12-14 | `lake env lean Audit/Section3_1TablesAxioms.lean` | 30 объявлений: 27 — `[propext, Classical.choice, Quot.sound]`, 3 (`Row`, `yes`, `no`) — без аксиом |
| 2026-12-14 | сверка клеток `table1`–`table3` с `.tex` скриптом | 276/276 клеток совпали (сноски сопоставлены по имени) |
| 2026-12-14 | отрицательный контроль (`A₁₈`, J-adm: `iff α=0` → `no`) | испорченная таблица не компилируется, как и должно быть |
| 2026-12-14 | `lake build` (+ `Section3_2`), первая попытка | ошибка: в `table4_simple` не закрыты строки `A₀₇`, затем `A₁₄`, `A₁₇`; доказательства дописаны, формулировки не менялись |
| 2026-12-14 | `lake build` (все разделы 1.1–3.2) | успешно, exit 0, 18276 jobs |
| 2026-12-14 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (только комментарий в `Section1_1.lean:34`) |
| 2026-12-14 | свежий `#print axioms` для 1.2–3.2 (10 файлов `Audit/`) | 435 объявлений: 430 — `[propext, Classical.choice, Quot.sound]`, 5 — без аксиом; `sorryAx` и нестандартных аксиом нет |
| 2026-12-14 | сверка `table4` с `.tex` (23 строки, 46 клеток, глазами) | расхождений нет |
| 2026-12-14 | отрицательный контроль (`A₁₂`, simple: `iff α≠0` → `yes`) | испорченная таблица не компилируется, как и должно быть |
| 2026-12-14 | `lake build` (+ `Section1_3Phi`, `Section2_0`) | успешно, exit 0, 18280 jobs |
| 2026-12-14 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (только комментарий в `Section1_1.lean:34`) |
| 2026-12-14 | `#print axioms`: `Audit/Section1_3PhiAxioms.lean`, `Audit/Section2_0Axioms.lean` | 4/4 и 5/5 объявлений — `[propext, Classical.choice, Quot.sound]` |
| 2026-12-14 | отрицательный контроль (`φ' = 2φ`; `ξ₁ = 0` вместо `ξ₀ = 0`) | обе испорченные формулировки не компилируются, как и должно быть |
| 2026-12-14 | единый проект: добавлен `Introduction.lean`, удалена заглушка `Basic.lean`, обновлены корневой файл и `README.md` | все 14 файлов импортируются корнем |
| 2026-12-14 | `lake build` с нуля (удалён `.lake/build`, кэш Mathlib сохранён) | успешно, exit 0, 4850 jobs (меньше прежнего: `import Mathlib` целиком больше не нужен); предупреждения только линтеров |
| 2026-12-14 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет (только комментарий в `Section1_1.lean:34`) |
| 2026-12-14 | `lake env lean Audit/AllAxioms.lean` (все константы проекта) | 2388 констант, своих аксиом 0, нестандартных аксиом 0 |
| 2026-12-14 | контроль аудита: временный модуль с `axiom` и `sorry` | аудит его отвергает, как и должно быть; модуль удалён |
| 2026-12-14 | итоговая проверка: `lake build`, поиск, все файлы `Audit/` | сборка exit 0 (4850 jobs); `sorry`/`admit`/`axiom` нет; `#print axioms` для 551 объявления: 546 стандартные, 5 без аксиом; все 2388 констант — без нестандартных аксиом |
| 2026-12-14 | `lake env lean Audit/Statements.lean` | по каждому утверждению статьи: файл, аксиомы, гипотезы; `Theorem5Existence` стоит в 19 теоремах, `EKLemma3` — в 2 |
| 2026-12-16 | новые файлы `General`, `Lemma3`, `Theorem5Exist`, `Volkov`, `Remark12`, `Final`; корень импортирует их | каждый компилируется (`lake env lean`), exit 0 |
| 2026-12-16 | `lake build` | успешно, exit 0, 6174 jobs; предупреждения только линтеров |
| 2026-12-16 | поиск `sorry`/`admit`/`axiom`/`native_decide` | нет |
| 2026-12-16 | `lake env lean Audit/AllAxioms.lean` | 2755 констант, своих аксиом 0, нестандартных аксиом 0, AUDIT OK |
| 2026-12-16 | `lake env lean Audit/Statements.lean` | 19 теорем с `Theorem5Existence` и 2 с `EKLemma3` — у всех есть `Final.*` без гипотез, стандартные аксиомы; ни одно из 2601 объявлений вне `Volkov.lean` его не использует |
| 2026-12-16 | `lake env lean Audit/PaperRemarks.lean` | exit 0 |
| 2026-12-17 | `lake build` (после очистки `.lake/build`, затем дособорка), аудиты `AllAxioms`, `Statements`, `PaperRemarks`, сверка 165 имён из README и отчёта, поиск `sorry`/`admit`/`axiom` | сборка exit 0, 6174 jobs; 2755 констант, нестандартных аксиом 0; 21/21 теорем имеют `Final.*`; все имена существуют; `sorry`/`admit`/`axiom` нет |
