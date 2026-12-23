/-
Copyright 2026 tonerio.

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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Algebraic communication model for inner product

Clean-room Lean 4 formalization of two-party deterministic and bounded-error probabilistic
algebraic communication protocols (Blanc, Dwivedi, Hansen, Limaye, and Mahajan, arXiv:2609.17082v2,
Section 2.2, Definitions 2.8 and 2.9) over `ℝ` and `ℂ`, together with the real inner-product
threshold set `S(IP_n)` and the complex inner-product zero locus `V(IP_n)`.
-/

@[expose] public section

namespace AlgCommIP

/-- The party speaking at an internal node of a two-party protocol. -/
inductive Party : Type where
  | alice
  | bob
  deriving DecidableEq

/-- A deterministic real algebraic set-recognition protocol tree at transcript length `r`.
    At each internal node, the active party broadcasts an arbitrary multivariate polynomial
    of their own `n`-coordinate input vector, and the referee branches three-way on the sign
    (`< 0`, `= 0`, `> 0`) of a test polynomial in the updated transcript. -/
inductive RealTree (n : ℕ) : ℕ → Type where
  | leaf {r : ℕ} (output : Bool) : RealTree n r
  | branch {r : ℕ} (sender : Party) (msg : MvPolynomial (Fin n) ℝ)
      (test : MvPolynomial (Fin (r + 1)) ℝ)
      (neg zero pos : RealTree n (r + 1)) : RealTree n r

/-- A deterministic complex algebraic set-recognition protocol tree at transcript length `r`.
    The referee branches two-way on `= 0` versus `≠ 0`. -/
inductive ComplexTree (n : ℕ) : ℕ → Type where
  | leaf {r : ℕ} (output : Bool) : ComplexTree n r
  | branch {r : ℕ} (sender : Party) (msg : MvPolynomial (Fin n) ℂ)
      (test : MvPolynomial (Fin (r + 1)) ℂ)
      (zero nonzero : ComplexTree n (r + 1)) : ComplexTree n r

/-- Maximum root-to-leaf internal node count of a real protocol tree. -/
def RealTree.depth {n r : ℕ} : RealTree n r → ℕ
  | .leaf _ => 0
  | .branch _ _ _ neg zero pos => 1 + max neg.depth (max zero.depth pos.depth)

/-- Maximum root-to-leaf internal node count of a complex protocol tree. -/
def ComplexTree.depth {n r : ℕ} : ComplexTree n r → ℕ
  | .leaf _ => 0
  | .branch _ _ _ zero nonzero => 1 + max zero.depth nonzero.depth

section Execution
open Classical

/-- Execute a real protocol tree on inputs `(x, y)` starting from transcript `h`. -/
noncomputable def RealTree.eval {n r : ℕ} :
    RealTree n r → (Fin n → ℝ) → (Fin n → ℝ) → (Fin r → ℝ) → Bool
  | .leaf out, _, _, _ => out
  | .branch sender msg test neg zero pos, x, y, h =>
    let val := match sender with
      | .alice => MvPolynomial.eval x msg
      | .bob => MvPolynomial.eval y msg
    let h' := Fin.snoc h val
    let t := MvPolynomial.eval h' test
    if t < 0 then neg.eval x y h'
    else if t = 0 then zero.eval x y h'
    else pos.eval x y h'

/-- Execute a complex protocol tree on inputs `(x, y)` starting from transcript `h`. -/
noncomputable def ComplexTree.eval {n r : ℕ} :
    ComplexTree n r → (Fin n → ℂ) → (Fin n → ℂ) → (Fin r → ℂ) → Bool
  | .leaf out, _, _, _ => out
  | .branch sender msg test zero nonzero, x, y, h =>
    let val := match sender with
      | .alice => MvPolynomial.eval x msg
      | .bob => MvPolynomial.eval y msg
    let h' := Fin.snoc h val
    let t := MvPolynomial.eval h' test
    if t = 0 then zero.eval x y h'
    else nonzero.eval x y h'

end Execution

/-- A finite-support probabilistic real algebraic protocol. -/
structure ProbRealProtocol (n : ℕ) where
  support : List (ℝ × RealTree n 0)
  pos_weights : ∀ entry ∈ support, (0 : ℝ) < entry.1
  sum_weights : (support.map Prod.fst).sum = 1

/-- A finite-support probabilistic complex algebraic protocol. -/
structure ProbComplexProtocol (n : ℕ) where
  support : List (ℝ × ComplexTree n 0)
  pos_weights : ∀ entry ∈ support, (0 : ℝ) < entry.1
  sum_weights : (support.map Prod.fst).sum = 1

/-- Worst-case tree depth across the support of a probabilistic real protocol. -/
def ProbRealProtocol.cost {n : ℕ} (P : ProbRealProtocol n) : ℕ :=
  (P.support.map fun entry => entry.2.depth).foldl max 0

/-- Worst-case tree depth across the support of a probabilistic complex protocol. -/
def ProbComplexProtocol.cost {n : ℕ} (P : ProbComplexProtocol n) : ℕ :=
  (P.support.map fun entry => entry.2.depth).foldl max 0

/-- Acceptance probability of a probabilistic real protocol on `(x, y)`. -/
noncomputable def ProbRealProtocol.acceptProb {n : ℕ} (P : ProbRealProtocol n)
    (x y : Fin n → ℝ) : ℝ :=
  ((P.support.filter fun entry => entry.2.eval x y Fin.elim0).map Prod.fst).sum

/-- Acceptance probability of a probabilistic complex protocol on `(x, y)`. -/
noncomputable def ProbComplexProtocol.acceptProb {n : ℕ} (P : ProbComplexProtocol n)
    (x y : Fin n → ℂ) : ℝ :=
  ((P.support.filter fun entry => entry.2.eval x y Fin.elim0).map Prod.fst).sum

/-- Bounded-error (`<= 1/3`) recognition over `ℝ`. -/
def ProbRealProtocol.Recognizes {n : ℕ} (P : ProbRealProtocol n)
    (target : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : Prop :=
  ∀ x y : Fin n → ℝ,
    (target x y → (2 : ℝ) / 3 ≤ P.acceptProb x y) ∧
    (¬ target x y → P.acceptProb x y ≤ (1 : ℝ) / 3)

/-- Bounded-error (`<= 1/3`) recognition over `ℂ`. -/
def ProbComplexProtocol.Recognizes {n : ℕ} (P : ProbComplexProtocol n)
    (target : (Fin n → ℂ) → (Fin n → ℂ) → Prop) : Prop :=
  ∀ x y : Fin n → ℂ,
    (target x y → (2 : ℝ) / 3 ≤ P.acceptProb x y) ∧
    (¬ target x y → P.acceptProb x y ≤ (1 : ℝ) / 3)

/-- The real inner-product threshold set `S(IP_n) = {(x, y) ∈ ℝ^n × ℝ^n | ∑ x_i y_i ≤ 0}`. -/
def RealIPSet (n : ℕ) (x y : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, x i * y i) ≤ 0

/-- The complex inner-product variety `V(IP_n) = {(x, y) ∈ ℂ^n × ℂ^n | ∑ x_i y_i = 0}`. -/
def ComplexIPZeroSet (n : ℕ) (x y : Fin n → ℂ) : Prop :=
  (∑ i : Fin n, x i * y i) = 0

end AlgCommIP
