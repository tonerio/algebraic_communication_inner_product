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

public import AlgCommIP.Proof

/-!
# Solution: exact 2n algebraic communication complexity of inner product

Exports the five target theorems stated in `Challenge.lean`.
-/

@[expose] public section

namespace AlgCommIP

theorem real_ip_lower_bound :
    ∀ (n : ℕ), 1 ≤ n → ∀ (P : ProbRealProtocol n), P.Recognizes (RealIPSet n) → 2 * n ≤ P.cost :=
  real_ip_lower_bound_proof

theorem complex_ip_lower_bound :
    ∀ (n : ℕ), 2 ≤ n → ∀ (P : ProbComplexProtocol n), P.Recognizes (ComplexIPZeroSet n) → 2 * n ≤ P.cost :=
  complex_ip_lower_bound_proof

theorem complex_ip_n1_cost_one :
    ∃ (P : ProbComplexProtocol 1), P.Recognizes (ComplexIPZeroSet 1) ∧ P.cost = 1 :=
  complex_ip_n1_cost_one_proof

theorem real_ip_upper_bound :
    ∀ (n : ℕ), ∃ (P : ProbRealProtocol n), P.Recognizes (RealIPSet n) ∧ P.cost = 2 * n :=
  real_ip_upper_bound_proof

theorem complex_ip_upper_bound :
    ∀ (n : ℕ), ∃ (P : ProbComplexProtocol n), P.Recognizes (ComplexIPZeroSet n) ∧ P.cost = 2 * n :=
  complex_ip_upper_bound_proof

end AlgCommIP
