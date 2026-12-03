/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Ben Green's Open Problem 78

*References:*
- [Gr24] [Ben Green's Open Problem 78](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.78)
- [JT20] Jing, Yifan, and Chieu-Minh Tran. "Minimal and nearly minimal measure expansions in
  connected unimodular groups." arXiv preprint [arXiv:2006.01824](https://arxiv.org/abs/2006.01824)
  (2020).
- [JTZ23a] Jing, Yifan, Chieu-Minh Tran, and Ruixiang Zhang. "A nonabelian Brunn-Minkowski
  inequality." Geometric and Functional Analysis 33.4 (2023): 1048–1100.
  arXiv preprint [arXiv:2101.07782](https://arxiv.org/abs/2101.07782).
- [JTZ23b] Jing, Yifan, Chieu-Minh Tran, and Ruixiang Zhang. "Measure doubling of small sets in
  $\mathrm{SO}(3, \mathbb{R})$." arXiv preprint [arXiv:2304.09619](https://arxiv.org/abs/2304.09619)
  (2023).
- [Ma24] Machado, Simon. "Minimal doubling for small subsets in compact Lie groups." arXiv
  preprint [arXiv:2401.14062](https://arxiv.org/abs/2401.14062) (2024).
-/

@[expose] public section

open MeasureTheory Measure
open scoped MatrixGroups Pointwise

namespace Green78

/-- The 3-dimensional special orthogonal group $\mathrm{SO}(3, \mathbb{R})$. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

noncomputable scoped instance : MeasurableSpace SO3 := borel SO3

scoped instance : BorelSpace SO3 := ⟨rfl⟩

noncomputable scoped instance : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)

scoped instance : BorelSpace SL(2, ℝ) := ⟨rfl⟩

/--
Let $\varepsilon > 0$. Suppose $A \subset \mathrm{SO}(3)$ is open and has sufficiently small
(in terms of $\varepsilon$) normalised Haar measure. Is $\mu(A \cdot A) \geqslant (4 - \varepsilon)\mu(A)$?

Following [JTZ23b, Theorem 1.1], we read "sufficiently small (in terms of $\varepsilon$) normalised
Haar measure" as the existence of a threshold $\delta > 0$ such that the bound holds whenever
$\mu(A) < \delta$.

The original question has been resolved positively by Jing, Tran and Zhang [JTZ23b].
-/
@[category research solved, question, AMS 22 28]
theorem green_78 :
    ∀ (μ : Measure SO3) [IsHaarMeasure μ] [IsProbabilityMeasure μ],
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ A : Set SO3,
        IsOpen A → μ.real A < δ → (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  sorry

/--
They [JTZ23b, Conjecture 1.3] make the rather precise conjecture that in fact
$\mu(A \cdot A) \geqslant \min(1, 4\mu(A)(1 - \mu(A)))$.
-/
@[category research open, AMS 22 28]
theorem green_78.variants.strong :
    ∀ (μ : Measure SO3) [IsHaarMeasure μ] [IsProbabilityMeasure μ] (A : Set SO3),
      IsOpen A → min 1 (4 * μ.real A * (1 - μ.real A)) ≤ μ.real (A * A) := by
  sorry

/--
Jing and Tran [JT20, Theorem 1.3] obtained the bound $\mu(A \cdot A) \geqslant (2 + \eta)\mu(A)$,
provided that $\mu(A)$ is sufficiently small, where $\eta \sim 10^{-12}$.
-/
@[category research solved, AMS 22 28]
theorem green_78.variants.jing_tran :
    ∃ η ≥ (10 : ℝ) ^ (-12 : ℤ),
      ∀ (μ : Measure SO3) [IsHaarMeasure μ] [IsProbabilityMeasure μ],
        ∃ δ > (0 : ℝ), ∀ A : Set SO3,
          IsOpen A → μ.real A < δ → (2 + η) * μ.real A ≤ μ.real (A * A) := by
  sorry

/--
Nothing better is possible, as follows by considering small neighbourhoods of a $1$-dimensional
subgroup.
-/
@[category research solved, AMS 22 28]
theorem green_78.variants.optimal :
    ∀ (μ : Measure SO3) [IsHaarMeasure μ] [IsProbabilityMeasure μ],
      ∀ δ > (0 : ℝ), ∃ A : Set SO3,
        IsOpen A ∧ A.Nonempty ∧ μ.real A < δ ∧ μ.real (A * A) < 4 * μ.real A := by
  sorry

/--
Interestingly, the question becomes easier in noncompact groups. For example, with $\mathrm{SO}(3)$
replaced by $\mathrm{SL}_2(\mathbb{R})$, it is shown in [JTZ23a] that
$\mu(A \cdot A) \geqslant 4\mu(A)$.
-/
@[category research solved, AMS 22 28]
theorem green_78.variants.sl2 :
    ∀ (μ : Measure SL(2, ℝ)) [IsHaarMeasure μ] (A : Set SL(2, ℝ)),
      IsOpen A → 4 * μ A ≤ μ (A * A) := by
  sorry

/--
Machado [Ma24] subsequently obtained a rather precise result in an arbitrary compact connected Lie
group.

Specialized to $\mathrm{SO}(3)$ [Ma24, Theorem 1.2], every compact $A \subseteq \mathrm{SO}(3)$ of
sufficiently small normalised Haar measure satisfies $\mu(A \cdot A) \geqslant (4 - \varepsilon)\mu(A)$.
-/
@[category research solved, AMS 22 28]
theorem green_78.variants.compact :
    ∀ (μ : Measure SO3) [IsHaarMeasure μ] [IsProbabilityMeasure μ],
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ A : Set SO3,
        IsCompact A → μ.real A < δ → (4 - ε) * μ.real A ≤ μ.real (A * A) := by
  sorry

end Green78
