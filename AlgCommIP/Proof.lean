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

public import AlgCommIP.Model
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact 2n algebraic communication complexity of inner product

We establish:
* `real_ip_lower_bound`: every bounded-error probabilistic real protocol for `S(IP_n)` has
  cost at least `2 * n` for all `n >= 1`.
* `complex_ip_lower_bound`: every bounded-error probabilistic complex protocol for `V(IP_n)`
  has cost at least `2 * n` for all `n >= 2`.
* `complex_ip_n1_cost_one`: sharpness at `n = 1` over `ℂ`, where `V(IP_1)` admits a valid
  bounded-error protocol of cost `1`.
* `real_ip_upper_bound` and `complex_ip_upper_bound`: matching deterministic upper bounds
  of cost `2 * n` for every `n : ℕ`.
-/

@[expose] public section

namespace AlgCommIP

open MvPolynomial

/-! ### Part 1: Algebraic core for the inner-product polynomial over characteristic-zero fields -/

namespace Core

abbrev JointVar (n : ℕ) := Fin n ⊕ Fin n
abbrev JointPoly (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (JointVar n) K
abbrev SinglePoly (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

section FieldBase

variable {K : Type*} [Field K]

noncomputable def liftLeft {n : ℕ} : SinglePoly K n →ₐ[K] JointPoly K n :=
  MvPolynomial.rename Sum.inl

noncomputable def liftRight {n : ℕ} : SinglePoly K n →ₐ[K] JointPoly K n :=
  MvPolynomial.rename Sum.inr

noncomputable def flipParties {n : ℕ} : JointPoly K n ≃ₐ[K] JointPoly K n :=
  MvPolynomial.renameEquiv K (Equiv.sumComm (Fin n) (Fin n))

noncomputable def innerProdPoly (K : Type*) [Field K] (n : ℕ) : JointPoly K n :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

lemma eval_innerProdPoly {n : ℕ} (x y : Fin n → K) :
    MvPolynomial.eval (Sum.elim x y) (innerProdPoly K n) = ∑ i : Fin n, x i * y i := by
  simp [innerProdPoly, map_sum]

lemma flipParties_innerProdPoly {n : ℕ} :
    flipParties (K := K) (innerProdPoly K n) = innerProdPoly K n := by
  simp only [innerProdPoly, map_sum, map_mul, flipParties, renameEquiv_apply, rename_X,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma flipParties_liftLeft {n : ℕ} (p : SinglePoly K n) :
    flipParties (K := K) (liftLeft p) = liftRight p := by
  simp [flipParties, liftLeft, liftRight, MvPolynomial.rename_rename, Function.comp_def]

lemma flipParties_liftRight {n : ℕ} (q : SinglePoly K n) :
    flipParties (K := K) (liftRight q) = liftLeft q := by
  simp [flipParties, liftLeft, liftRight, MvPolynomial.rename_rename, Function.comp_def]

lemma eval_liftLeft {n : ℕ} (x y : Fin n → K) (p : SinglePoly K n) :
    MvPolynomial.eval (Sum.elim x y) (liftLeft p) = MvPolynomial.eval x p := by
  simp [liftLeft, MvPolynomial.eval_rename, Function.comp_def]

lemma eval_liftRight {n : ℕ} (x y : Fin n → K) (q : SinglePoly K n) :
    MvPolynomial.eval (Sum.elim x y) (liftRight q) = MvPolynomial.eval y q := by
  simp [liftRight, MvPolynomial.eval_rename, Function.comp_def]

section PrimalityAndVanishing

variable {n : ℕ}

def coord0 (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def coord1 (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

lemma coord1_ne_coord0 (hn : 2 ≤ n) : coord1 hn ≠ coord0 hn := by
  intro h
  have hval : (1 : ℕ) = 0 := congrArg Fin.val h
  omega

abbrev CoeffVar (n : ℕ) (hn : 2 ≤ n) := { v : JointVar n // v ≠ Sum.inr (coord0 hn) }
abbrev CoeffRing (K : Type*) [CommSemiring K] (n : ℕ) (hn : 2 ≤ n) :=
  MvPolynomial (CoeffVar n hn) K

def splitY0Equiv (hn : 2 ≤ n) : Option (CoeffVar n hn) ≃ JointVar n where
  toFun
    | none => Sum.inr (coord0 hn)
    | some v => v.1
  invFun v := if hv : v = Sum.inr (coord0 hn) then none else some ⟨v, hv⟩
  left_inv o := by
    cases o with
    | none => simp
    | some v => simp [v.2]
  right_inv v := by
    by_cases hv : v = Sum.inr (coord0 hn)
    · simp [hv]
    · simp [hv]

noncomputable def asUniY0 (hn : 2 ≤ n) : JointPoly K n ≃ₐ[K] Polynomial (CoeffRing K n hn) :=
  (MvPolynomial.renameEquiv K (splitY0Equiv hn).symm).trans
    (MvPolynomial.optionEquivLeft K (CoeffVar n hn))

def varX0 (hn : 2 ≤ n) : CoeffVar n hn := ⟨Sum.inl (coord0 hn), by simp⟩

noncomputable def leadX0 (hn : 2 ≤ n) : CoeffRing K n hn := MvPolynomial.X (varX0 hn)

noncomputable def restSum (hn : 2 ≤ n) : CoeffRing K n hn :=
  ∑ i : Fin n,
    if h : i = coord0 hn then (0 : CoeffRing K n hn)
    else MvPolynomial.X ⟨Sum.inl i, by simp⟩ * MvPolynomial.X ⟨Sum.inr i, by simp [h]⟩

lemma asUniY0_X_inl (hn : 2 ≤ n) (i : Fin n) :
    asUniY0 (K := K) hn (MvPolynomial.X (Sum.inl i)) =
      Polynomial.C (MvPolynomial.X ⟨Sum.inl i, by simp⟩) := by
  simp [asUniY0, splitY0Equiv]

lemma asUniY0_X_inr_coord0 (hn : 2 ≤ n) :
    asUniY0 (K := K) hn (MvPolynomial.X (Sum.inr (coord0 hn))) = Polynomial.X := by
  simp [asUniY0, splitY0Equiv]

lemma asUniY0_X_inr_ne (hn : 2 ≤ n) {i : Fin n} (hi : i ≠ coord0 hn) :
    asUniY0 (K := K) hn (MvPolynomial.X (Sum.inr i)) =
      Polynomial.C (MvPolynomial.X ⟨Sum.inr i, by simp [hi]⟩) := by
  simp [asUniY0, splitY0Equiv, hi]

lemma asUniY0_innerProdPoly (hn : 2 ≤ n) :
    asUniY0 (K := K) hn (innerProdPoly K n) =
      Polynomial.C (leadX0 (K := K) hn) * Polynomial.X + Polynomial.C (restSum (K := K) hn) := by
  unfold innerProdPoly
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (coord0 hn))]
  rw [map_mul, asUniY0_X_inl, asUniY0_X_inr_coord0]
  congr 1
  rw [restSum, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (coord0 hn))]
  simp only [↓reduceDIte, map_zero, zero_add]
  apply Finset.sum_congr rfl; intro i hi
  have hne : i ≠ coord0 hn := (Finset.mem_erase.mp hi).1
  simp only [hne, ↓reduceDIte, map_mul, asUniY0_X_inl, asUniY0_X_inr_ne hn hne]

lemma leadX0_ne_zero (hn : 2 ≤ n) : leadX0 (K := K) hn ≠ 0 :=
  MvPolynomial.X_ne_zero (varX0 hn)

lemma asUniY0_innerProdPoly_natDegree (hn : 2 ≤ n) :
    (asUniY0 (K := K) hn (innerProdPoly K n)).natDegree = 1 := by
  rw [asUniY0_innerProdPoly hn]
  have h1 : (Polynomial.C (leadX0 (K := K) hn) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_X _ (leadX0_ne_zero hn)]
  have h2 : (Polynomial.C (restSum (K := K) hn)).natDegree <
      (Polynomial.C (leadX0 (K := K) hn) * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]
    exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

lemma asUniY0_innerProdPoly_ne_zero (hn : 2 ≤ n) :
    asUniY0 (K := K) hn (innerProdPoly K n) ≠ 0 := by
  intro h
  have hd := asUniY0_innerProdPoly_natDegree (K := K) hn
  rw [h, Polynomial.natDegree_zero] at hd
  exact Nat.zero_ne_one hd

lemma innerProdPoly_ne_zero (hn : 2 ≤ n) : innerProdPoly K n ≠ 0 := by
  intro h
  apply asUniY0_innerProdPoly_ne_zero (K := K) hn
  rw [h, map_zero]

abbrev SubCoeffVar (n : ℕ) (hn : 2 ≤ n) := { u : CoeffVar n hn // u ≠ varX0 hn }

def splitX0Equiv (hn : 2 ≤ n) : Option (SubCoeffVar n hn) ≃ CoeffVar n hn where
  toFun
    | none => varX0 hn
    | some u => u.1
  invFun u := if hu : u = varX0 hn then none else some ⟨u, hu⟩
  left_inv o := by
    cases o with
    | none => simp
    | some u => simp [u.2]
  right_inv u := by
    by_cases hu : u = varX0 hn
    · simp [hu]
    · simp [hu]

noncomputable def asUniX0 (hn : 2 ≤ n) :
    CoeffRing K n hn ≃ₐ[K] Polynomial (MvPolynomial (SubCoeffVar n hn) K) :=
  (MvPolynomial.renameEquiv K (splitX0Equiv hn).symm).trans
    (MvPolynomial.optionEquivLeft K (SubCoeffVar n hn))

lemma asUniX0_leadX0 (hn : 2 ≤ n) : asUniX0 (K := K) hn (leadX0 hn) = Polynomial.X := by
  simp [asUniX0, leadX0, splitX0Equiv]

noncomputable def evalX0Zero (hn : 2 ≤ n) : CoeffRing K n hn →+* MvPolynomial (SubCoeffVar n hn) K :=
  (Polynomial.evalRingHom 0).comp (asUniX0 (K := K) hn).toRingHom

lemma evalX0Zero_eq_zero_iff (hn : 2 ≤ n) (a : CoeffRing K n hn) :
    evalX0Zero (K := K) hn a = 0 ↔ leadX0 (K := K) hn ∣ a := by
  constructor
  · intro h0
    change (asUniX0 (K := K) hn a).eval 0 = 0 at h0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
    rcases Polynomial.X_dvd_iff.mpr h0 with ⟨q, hq⟩
    refine ⟨(asUniX0 (K := K) hn).symm q, ?_⟩
    apply (asUniX0 (K := K) hn).injective
    rw [map_mul, asUniX0_leadX0, AlgEquiv.apply_symm_apply]
    exact hq
  · rintro ⟨b, rfl⟩
    change (asUniX0 (K := K) hn (leadX0 hn * b)).eval 0 = 0
    rw [map_mul, asUniX0_leadX0, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

lemma evalX0Zero_leadX0 (hn : 2 ≤ n) : evalX0Zero (K := K) hn (leadX0 hn) = 0 :=
  (evalX0Zero_eq_zero_iff (K := K) hn _).mpr (dvd_refl _)

lemma evalX0Zero_restSum_ne_zero (hn : 2 ≤ n) : evalX0Zero (K := K) hn (restSum hn) ≠ 0 := by
  intro hzero
  rcases (evalX0Zero_eq_zero_iff (K := K) hn _).mp hzero with ⟨b, hb⟩
  let a : CoeffVar n hn → K := fun v =>
    if v.1 = Sum.inl (coord1 hn) ∨ v.1 = Sum.inr (coord1 hn) then 1 else 0
  have haX0 : MvPolynomial.eval a (leadX0 (K := K) hn) = 0 := by
    have hne : coord0 hn ≠ coord1 hn := (coord1_ne_coord0 hn).symm
    simp [leadX0, varX0, a, hne]
  have hval : MvPolynomial.eval a (restSum (K := K) hn) = 1 := by
    unfold restSum
    rw [map_sum, Finset.sum_eq_single (coord1 hn)]
    · have hne : coord1 hn ≠ coord0 hn := coord1_ne_coord0 hn
      simp [hne, a]
    · intro i _ hi
      by_cases h0 : i = coord0 hn
      · simp [h0]
      · simp [h0, a, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzeroEval : MvPolynomial.eval a (restSum (K := K) hn) = 0 := by
    rw [hb, map_mul, haX0, zero_mul]
  rw [hval] at hzeroEval
  exact one_ne_zero hzeroEval

lemma C_leadX0_dvd_of_map_zero (hn : 2 ≤ n) (q : Polynomial (CoeffRing K n hn))
    (hq : q.map (evalX0Zero (K := K) hn) = 0) :
    Polynomial.C (leadX0 (K := K) hn) ∣ q := by
  have hcoeff : ∀ k : ℕ, leadX0 (K := K) hn ∣ q.coeff k := by
    intro k
    rw [← evalX0Zero_eq_zero_iff (K := K) hn]
    have hk := congrArg (fun p : Polynomial _ => p.coeff k) hq
    simpa [Polynomial.coeff_map] using hk
  choose f hf using hcoeff
  refine ⟨∑ k ∈ q.support, Polynomial.monomial k (f k), ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change q.coeff k =
    (Polynomial.C (leadX0 (K := K) hn) * ∑ j ∈ q.support, Polynomial.monomial j (f j)).coeff k
  rw [Polynomial.coeff_C_mul]
  have hsum : (∑ j ∈ q.support, Polynomial.monomial j (f j)).coeff k =
      ∑ j ∈ q.support, (Polynomial.monomial j (f j)).coeff k := by
    change (Polynomial.lcoeff (CoeffRing K n hn) k)
      (∑ j ∈ q.support, Polynomial.monomial j (f j)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ q.support
  · rw [Finset.sum_eq_single k]
    · simp [hf k]
    · intro j _ hjk
      simp [hjk]
    · intro h
      exact absurd hk h
  · rw [Polynomial.notMem_support_iff.mp hk, Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      simp [hjk]

lemma asUniY0_dvd_of_mul_leadX0 (hn : 2 ≤ n) (g : Polynomial (CoeffRing K n hn))
    (h : asUniY0 (K := K) hn (innerProdPoly K n) ∣ Polynomial.C (leadX0 hn) * g) :
    asUniY0 (K := K) hn (innerProdPoly K n) ∣ g := by
  rcases h with ⟨q, hq⟩
  have hmap := congrArg (Polynomial.map (evalX0Zero (K := K) hn)) hq
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, evalX0Zero_leadX0,
    map_zero, zero_mul] at hmap
  rw [asUniY0_innerProdPoly hn, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X, evalX0Zero_leadX0, map_zero, zero_mul, zero_add] at hmap
  have hCne : Polynomial.C (evalX0Zero (K := K) hn (restSum hn)) ≠ 0 := fun hc =>
    evalX0Zero_restSum_ne_zero (K := K) hn (Polynomial.C_eq_zero.mp hc)
  have hq0 : q.map (evalX0Zero (K := K) hn) = 0 :=
    (mul_eq_zero.mp hmap.symm).resolve_left hCne
  rcases C_leadX0_dvd_of_map_zero (K := K) hn q hq0 with ⟨q1, rfl⟩
  refine ⟨q1, ?_⟩
  have hC0 : Polynomial.C (leadX0 (K := K) hn) ≠ 0 := fun hc =>
    leadX0_ne_zero (K := K) hn (Polynomial.C_eq_zero.mp hc)
  apply mul_left_cancel₀ hC0
  calc
    Polynomial.C (leadX0 hn) * g =
        asUniY0 hn (innerProdPoly K n) * (Polynomial.C (leadX0 hn) * q1) := hq
    _ = Polynomial.C (leadX0 hn) * (asUniY0 hn (innerProdPoly K n) * q1) := by ring

lemma asUniY0_dvd_of_mul_leadX0_pow (hn : 2 ≤ n) (d : ℕ) (g : Polynomial (CoeffRing K n hn))
    (h : asUniY0 (K := K) hn (innerProdPoly K n) ∣ Polynomial.C (leadX0 hn) ^ d * g) :
    asUniY0 (K := K) hn (innerProdPoly K n) ∣ g := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    apply asUniY0_dvd_of_mul_leadX0 (K := K) hn
    have heq : Polynomial.C (leadX0 (K := K) hn) * (Polynomial.C (leadX0 hn) ^ d * g) =
        Polynomial.C (leadX0 hn) ^ (d + 1) * g := by ring
    rw [heq]
    exact h

noncomputable def homogRem (hn : 2 ≤ n) (f : Polynomial (CoeffRing K n hn)) : CoeffRing K n hn :=
  ∑ j ∈ Finset.range (f.natDegree + 1),
    f.coeff j * (-(restSum (K := K) hn)) ^ j * (leadX0 (K := K) hn) ^ (f.natDegree - j)

lemma asUniY0_dvd_leadX0_pow_sub_homogRem (hn : 2 ≤ n) (f : Polynomial (CoeffRing K n hn)) :
    asUniY0 (K := K) hn (innerProdPoly K n) ∣
      Polynomial.C (leadX0 hn) ^ f.natDegree * f - Polynomial.C (homogRem hn f) := by
  have hdecomp : Polynomial.C (leadX0 (K := K) hn) ^ f.natDegree * f -
      Polynomial.C (homogRem hn f) =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (f.coeff j) * Polynomial.C (leadX0 hn) ^ (f.natDegree - j) *
          ((Polynomial.C (leadX0 hn) * Polynomial.X) ^ j -
            (Polynomial.C (-(restSum (K := K) hn))) ^ j) := by
    have hmul : Polynomial.C (leadX0 (K := K) hn) ^ f.natDegree * f =
        ∑ j ∈ Finset.range (f.natDegree + 1),
          Polynomial.C (leadX0 hn) ^ f.natDegree * (Polynomial.C (f.coeff j) * Polynomial.X ^ j) := by
      rw [← Finset.mul_sum, ← Polynomial.as_sum_range_C_mul_X_pow f]
    rw [hmul, homogRem, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : Polynomial.C (leadX0 (K := K) hn) ^ f.natDegree =
        Polynomial.C (leadX0 hn) ^ (f.natDegree - j) * Polynomial.C (leadX0 hn) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    simp only [map_mul, map_pow]
    rw [hpow]
    ring
  rw [hdecomp]
  refine Finset.dvd_sum fun j _ => ?_
  have hdvd := sub_dvd_pow_sub_pow (Polynomial.C (leadX0 (K := K) hn) * Polynomial.X)
    (Polynomial.C (-(restSum (K := K) hn))) j
  have hip : Polynomial.C (leadX0 (K := K) hn) * Polynomial.X -
      Polynomial.C (-(restSum (K := K) hn)) = asUniY0 hn (innerProdPoly K n) := by
    rw [asUniY0_innerProdPoly hn, map_neg, sub_neg_eq_add]
  rw [hip] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

lemma asUniY0_dvd_C_iff (hn : 2 ≤ n) (h : CoeffRing K n hn) :
    asUniY0 (K := K) hn (innerProdPoly K n) ∣ Polynomial.C h ↔ h = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      exact Polynomial.C_eq_zero.mp hq
    · have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_C,
        Polynomial.natDegree_mul (asUniY0_innerProdPoly_ne_zero (K := K) hn) hq0,
        asUniY0_innerProdPoly_natDegree (K := K) hn] at hdeg
      omega
  · rintro rfl
    simp

theorem innerProdPoly_prime (hn : 2 ≤ n) (f g : JointPoly K n)
    (h : innerProdPoly K n ∣ f * g) :
    innerProdPoly K n ∣ f ∨ innerProdPoly K n ∣ g := by
  have hu : asUniY0 (K := K) hn (innerProdPoly K n) ∣ asUniY0 hn f * asUniY0 hn g := by
    rcases h with ⟨q, hq⟩
    exact ⟨asUniY0 hn q, by rw [← map_mul, hq, map_mul]⟩
  set P := asUniY0 (K := K) hn (innerProdPoly K n)
  set F := asUniY0 (K := K) hn f
  set G := asUniY0 (K := K) hn g
  set rf := homogRem (K := K) hn F
  set rg := homogRem (K := K) hn G
  have h1 : P ∣ Polynomial.C (leadX0 hn) ^ F.natDegree * F - Polynomial.C rf :=
    asUniY0_dvd_leadX0_pow_sub_homogRem (K := K) hn F
  have h2 : P ∣ Polynomial.C (leadX0 hn) ^ G.natDegree * G - Polynomial.C rg :=
    asUniY0_dvd_leadX0_pow_sub_homogRem (K := K) hn G
  have hprod : P ∣ Polynomial.C (leadX0 hn) ^ F.natDegree * F *
      (Polynomial.C (leadX0 hn) ^ G.natDegree * G) := by
    have heq : Polynomial.C (leadX0 (K := K) hn) ^ F.natDegree * F *
        (Polynomial.C (leadX0 hn) ^ G.natDegree * G) =
        Polynomial.C (leadX0 hn) ^ F.natDegree * Polynomial.C (leadX0 hn) ^ G.natDegree *
          (F * G) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_right hu _
  have hdiff : P ∣ Polynomial.C (leadX0 hn) ^ F.natDegree * F *
      (Polynomial.C (leadX0 hn) ^ G.natDegree * G) - Polynomial.C (rf * rg) := by
    have hid : Polynomial.C (leadX0 (K := K) hn) ^ F.natDegree * F *
        (Polynomial.C (leadX0 hn) ^ G.natDegree * G) - Polynomial.C (rf * rg) =
        (Polynomial.C (leadX0 hn) ^ F.natDegree * F - Polynomial.C rf) *
          (Polynomial.C (leadX0 hn) ^ G.natDegree * G) +
        Polynomial.C rf * (Polynomial.C (leadX0 hn) ^ G.natDegree * G - Polynomial.C rg) := by
      rw [map_mul]
      ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have hC : P ∣ Polynomial.C (rf * rg) := by
    have hid : Polynomial.C (rf * rg) =
        Polynomial.C (leadX0 hn) ^ F.natDegree * F *
          (Polynomial.C (leadX0 hn) ^ G.natDegree * G) -
        (Polynomial.C (leadX0 hn) ^ F.natDegree * F *
          (Polynomial.C (leadX0 hn) ^ G.natDegree * G) - Polynomial.C (rf * rg)) := by ring
    rw [hid]
    exact dvd_sub hprod hdiff
  have hrfg : rf * rg = 0 := (asUniY0_dvd_C_iff (K := K) hn (rf * rg)).mp hC
  rcases mul_eq_zero.mp hrfg with hrf | hrg
  · left
    rw [hrf, map_zero, sub_zero] at h1
    rcases asUniY0_dvd_of_mul_leadX0_pow (K := K) hn F.natDegree F h1 with ⟨q, hq⟩
    refine ⟨(asUniY0 (K := K) hn).symm q, ?_⟩
    apply (asUniY0 (K := K) hn).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hq
  · right
    rw [hrg, map_zero, sub_zero] at h2
    rcases asUniY0_dvd_of_mul_leadX0_pow (K := K) hn G.natDegree G h2 with ⟨q, hq⟩
    refine ⟨(asUniY0 (K := K) hn).symm q, ?_⟩
    apply (asUniY0 (K := K) hn).injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hq

lemma innerProdPoly_not_dvd_X0 (hn : 2 ≤ n) :
    ¬ (innerProdPoly K n ∣ MvPolynomial.X (Sum.inl (coord0 hn))) := by
  rintro ⟨q, hq⟩
  have hu : asUniY0 (K := K) hn (innerProdPoly K n) ∣ Polynomial.C (leadX0 hn) := by
    refine ⟨asUniY0 hn q, ?_⟩
    have h1 := congrArg (asUniY0 (K := K) hn) hq
    rw [asUniY0_X_inl hn (coord0 hn), map_mul] at h1
    exact h1
  exact leadX0_ne_zero (K := K) hn ((asUniY0_dvd_C_iff (K := K) hn _).mp hu)

lemma eval_asUniY0 (hn : 2 ≤ n) (z : JointVar n → K) (f : JointPoly K n) :
    Polynomial.eval₂ (MvPolynomial.eval (fun v : CoeffVar n hn => z v.1))
      (z (Sum.inr (coord0 hn))) (asUniY0 (K := K) hn f) = MvPolynomial.eval z f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [asUniY0, Polynomial.eval₂_C]
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
    congr 1
    by_cases hv : v = Sum.inr (coord0 hn)
    · subst hv
      rw [asUniY0_X_inr_coord0 hn, Polynomial.eval₂_X, MvPolynomial.eval_X]
    · have hX : asUniY0 (K := K) hn (MvPolynomial.X v) = Polynomial.C (MvPolynomial.X ⟨v, hv⟩) := by
        simp [asUniY0, splitY0Equiv, hv]
      rw [hX, Polynomial.eval₂_C, MvPolynomial.eval_X, MvPolynomial.eval_X]

theorem innerProdPoly_dvd_of_vanish [Infinite K] (hn : 2 ≤ n) (f : JointPoly K n)
    (hvan : ∀ x y : Fin n → K, (∑ i : Fin n, x i * y i) = 0 →
      MvPolynomial.eval (Sum.elim x y) f = 0) :
    innerProdPoly K n ∣ f := by
  set F := asUniY0 (K := K) hn f
  set r := homogRem (K := K) hn F
  have hXr : leadX0 (K := K) hn * r = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, map_mul]
    by_cases ha0 : a (varX0 hn) = 0
    · simp [leadX0, ha0]
    · suffices hr0 : MvPolynomial.eval a r = 0 by rw [hr0, mul_zero]
      let x : Fin n → K := fun i => a ⟨Sum.inl i, by simp⟩
      let y0 : K := -(MvPolynomial.eval a (restSum (K := K) hn)) / a (varX0 hn)
      let y : Fin n → K := fun i =>
        if hi : i = coord0 hn then y0 else a ⟨Sum.inr i, by simp [hi]⟩
      have hxy_rest : (fun v : CoeffVar n hn => Sum.elim x y v.1) = a := by
        funext v
        rcases v with ⟨s, hs⟩
        cases s with
        | inl i => rfl
        | inr i =>
          have hi : i ≠ coord0 hn := fun h => hs (by simp [h])
          simp [y, hi]
      have hip0 : ∑ i : Fin n, x i * y i = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (coord0 hn))]
        have htail : ∑ i ∈ Finset.univ.erase (coord0 hn), x i * y i =
            MvPolynomial.eval a (restSum (K := K) hn) := by
          unfold restSum
          rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (coord0 hn))]
          simp only [↓reduceDIte, map_zero, zero_add]
          apply Finset.sum_congr rfl; intro i hi
          have hne : i ≠ coord0 hn := (Finset.mem_erase.mp hi).1
          simp [hne, x, y]
        rw [htail]
        have hx0 : x (coord0 hn) = a (varX0 hn) := rfl
        have hy0 : y (coord0 hn) = y0 := by simp [y]
        rw [hx0, hy0]
        dsimp only [y0]
        field_simp [ha0]
        ring
      have hf0 : MvPolynomial.eval (Sum.elim x y) f = 0 := hvan x y hip0
      rcases asUniY0_dvd_leadX0_pow_sub_homogRem (K := K) hn F with ⟨Q, hQ⟩
      have heval := congrArg (Polynomial.eval₂ (MvPolynomial.eval a) y0) hQ
      have hEvalF : Polynomial.eval₂ (MvPolynomial.eval a) y0 F = 0 := by
        have h := eval_asUniY0 (K := K) hn (Sum.elim x y) f
        have hy0' : Sum.elim x y (Sum.inr (coord0 hn)) = y0 := by simp [y]
        rw [hxy_rest, hy0', hf0] at h
        exact h
      have hEvalIP : Polynomial.eval₂ (MvPolynomial.eval a) y0 (asUniY0 hn (innerProdPoly K n)) = 0 := by
        have h := eval_asUniY0 (K := K) hn (Sum.elim x y) (innerProdPoly K n)
        have hy0' : Sum.elim x y (Sum.inr (coord0 hn)) = y0 := by simp [y]
        rw [hxy_rest, hy0', eval_innerProdPoly, hip0] at h
        exact h
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        hEvalF, hEvalIP, mul_zero, zero_sub, zero_mul] at heval
      exact neg_eq_zero.mp heval
  have hr0 : r = 0 := (mul_eq_zero.mp hXr).resolve_left (leadX0_ne_zero (K := K) hn)
  have hdvd := asUniY0_dvd_leadX0_pow_sub_homogRem (K := K) hn F
  rw [show homogRem (K := K) hn F = 0 from hr0, map_zero, sub_zero] at hdvd
  rcases asUniY0_dvd_of_mul_leadX0_pow (K := K) hn F.natDegree F hdvd with ⟨q, hq⟩
  refine ⟨(asUniY0 (K := K) hn).symm q, ?_⟩
  apply (asUniY0 (K := K) hn).injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact hq

end PrimalityAndVanishing

section DerivationKernel

variable {n : ℕ}

lemma euler_zero_implies_const_deriv [CharZero K] (p : SinglePoly K n)
    (hp : ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i p = 0) :
    ∀ i : Fin n, MvPolynomial.pderiv i p = 0 := by
  have hcoeff_mon : ∀ (q : SinglePoly K n) (m : Fin n →₀ ℕ),
      (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i q).coeff m =
        ((∑ i : Fin n, m i : ℕ) : K) * q.coeff m := by
    intro q m
    induction q using MvPolynomial.induction_on' with
    | monomial u r =>
      simp only [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      by_cases hmu : u = m
      · subst hmu
        simp [Finset.sum_mul, Nat.cast_sum]
      · simp [hmu]
    | add p1 p2 hp1 hp2 =>
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      have hadd1 : ∀ a b : SinglePoly K n, (a + b).coeff m = a.coeff m + b.coeff m := fun a b => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [hadd1, hadd1, hp1, hp2]
      ring
  have hconst : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm
      simp [MvPolynomial.coeff_C]
    · have hne0 : (0 : Fin n →₀ ℕ) ≠ m := Ne.symm hm
      simp only [MvPolynomial.coeff_C, hne0, ↓reduceIte]
      have h0 : (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i p).coeff m = 0 := by
        rw [hp, AddMonoidAlgebra.coeff_zero]
        rfl
      rw [hcoeff_mon p m] at h0
      have hsum_ne : (∑ i : Fin n, m i : ℕ) ≠ 0 := by
        intro hsum
        apply hm
        ext i
        have hi := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        simpa using hi
      have hcast_ne : ((∑ i : Fin n, m i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hsum_ne
      exact (mul_eq_zero.mp h0).resolve_left hcast_ne
  intro i
  rw [hconst, MvPolynomial.pderiv_C]

lemma exists_nonradial_kernel_vec [CharZero K] (hn : 2 ≤ n) {a : ℕ} (ha : a < n)
    (msgs : Fin a → SinglePoly K n) :
    ∃ c : Fin n → SinglePoly K n,
      (∀ k : Fin a, ∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k) = 0) ∧
      (∃ i j : Fin n, c i * MvPolynomial.X j ≠ c j * MvPolynomial.X i) := by
  by_cases heuler : ∀ k : Fin a, ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k) = 0
  · refine ⟨fun i => if i = coord0 hn then 1 else 0, ?_, ?_⟩
    · intro k
      have hpd := euler_zero_implies_const_deriv (msgs k) (heuler k)
      simp [hpd]
    · refine ⟨coord0 hn, coord1 hn, ?_⟩
      have hne : coord1 hn ≠ coord0 hn := coord1_ne_coord0 hn
      simp [hne, MvPolynomial.X_ne_zero]
  · push Not at heuler
    rcases heuler with ⟨k0, hk0⟩
    let D := SinglePoly K n
    let F := FractionRing D
    let J : Matrix (Fin a) (Fin n) F := fun k i =>
      algebraMap D F (MvPolynomial.pderiv i (msgs k))
    let T : (Fin n → F) →ₗ[F] (Fin a → F) := Matrix.mulVecLin J
    have hnotinj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
      omega
    have hker : ∃ v : Fin n → F, v ≠ 0 ∧ T v = 0 := by
      by_contra hnone
      push Not at hnone
      apply hnotinj
      intro u w huw
      have hdiff : T (u - w) = 0 := by rw [map_sub, huw, sub_self]
      by_contra hne
      exact hnone (u - w) (sub_ne_zero.mpr hne) hdiff
    rcases hker with ⟨v, hv0, hTv⟩
    have hmk : ∀ i : Fin n, ∃ pair : D × nonZeroDivisors D,
        IsLocalization.mk' F pair.1 pair.2 = v i :=
      fun i => IsLocalization.mk'_surjective (nonZeroDivisors D) (v i)
    choose pair hpair using hmk
    let num : Fin n → D := fun i => (pair i).1
    let den : Fin n → nonZeroDivisors D := fun i => (pair i).2
    let M : D := ∏ j : Fin n, (den j : D)
    have hMne : M ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact nonZeroDivisors.ne_zero (den j).2
    let c : Fin n → D := fun i => num i * ∏ j ∈ Finset.univ.erase i, (den j : D)
    have hc_eq : ∀ i : Fin n, algebraMap D F (c i) = algebraMap D F M * v i := by
      intro i
      have hMsplit : M = (den i : D) * ∏ j ∈ Finset.univ.erase i, (den j : D) :=
        (Finset.mul_prod_erase Finset.univ (fun j => (den j : D)) (Finset.mem_univ i)).symm
      rw [hMsplit, map_mul, map_mul, ← hpair i]
      have hspec := IsLocalization.mk'_spec' F (num i) (den i)
      calc
        algebraMap D F (num i) * algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D))
            = algebraMap D F (den i : D) * IsLocalization.mk' F (num i) (den i) *
                algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D)) := by rw [hspec]
        _ = algebraMap D F (den i : D) *
              algebraMap D F (∏ j ∈ Finset.univ.erase i, (den j : D)) *
              IsLocalization.mk' F (num i) (den i) := by ring
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hv0
      funext i
      have h1 : algebraMap D F M * v i = 0 := by
        rw [← hc_eq i, hc0, Pi.zero_apply, map_zero]
      have hM_F : algebraMap D F M ≠ 0 := fun h0 =>
        hMne (IsFractionRing.injective D F (by rw [h0, map_zero]))
      exact (mul_eq_zero.mp h1).resolve_left hM_F
    have hc_ker : ∀ k : Fin a, ∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k) = 0 := by
      intro k
      apply IsFractionRing.injective D F
      rw [map_zero, map_sum]
      have hTv_k : ∑ i : Fin n, J k i * v i = 0 := by
        have hk := congrFun hTv k
        simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hk
      calc
        ∑ i : Fin n, algebraMap D F (c i * MvPolynomial.pderiv i (msgs k))
            = ∑ i : Fin n, (algebraMap D F M * v i) * J k i := by
                apply Finset.sum_congr rfl; intro i _
                rw [map_mul, hc_eq i]
        _ = algebraMap D F M * ∑ i : Fin n, J k i * v i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hTv_k, mul_zero]
    refine ⟨c, hc_ker, ?_⟩
    by_contra hprop
    push Not at hprop
    have hj0 : ∃ j0 : Fin n, c j0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hj0 with ⟨j0, hj0⟩
    have hzero : c j0 * (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k0)) = 0 := by
      calc
        c j0 * (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i (msgs k0))
            = ∑ i : Fin n, (c j0 * MvPolynomial.X i) * MvPolynomial.pderiv i (msgs k0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, (c i * MvPolynomial.X j0) * MvPolynomial.pderiv i (msgs k0) := by
                refine Finset.sum_congr rfl fun i _ => by rw [hprop j0 i]
        _ = MvPolynomial.X j0 * (∑ i : Fin n, c i * MvPolynomial.pderiv i (msgs k0)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hc_ker k0, mul_zero]
    exact hk0 ((mul_eq_zero.mp hzero).resolve_left hj0)

noncomputable def leftDeriv (c : Fin n → SinglePoly K n) (f : JointPoly K n) : JointPoly K n :=
  ∑ i : Fin n, liftLeft (c i) * MvPolynomial.pderiv (Sum.inl i) f

lemma leftDeriv_C (c : Fin n → SinglePoly K n) (α : K) :
    leftDeriv c (MvPolynomial.C α) = 0 := by
  simp [leftDeriv]

lemma leftDeriv_add (c : Fin n → SinglePoly K n) (f g : JointPoly K n) :
    leftDeriv c (f + g) = leftDeriv c f + leftDeriv c g := by
  simp [leftDeriv, map_add, mul_add, Finset.sum_add_distrib]

lemma leftDeriv_mul (c : Fin n → SinglePoly K n) (f g : JointPoly K n) :
    leftDeriv c (f * g) = f * leftDeriv c g + leftDeriv c f * g := by
  simp only [leftDeriv, MvPolynomial.pderiv_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

lemma leftDeriv_pow_succ (c : Fin n → SinglePoly K n) (f : JointPoly K n) (m : ℕ) :
    leftDeriv c (f ^ (m + 1)) = ((m + 1 : ℕ) : JointPoly K n) * f ^ m * leftDeriv c f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, leftDeriv_mul, ih]
    push_cast
    ring

lemma leftDeriv_liftRight (c : Fin n → SinglePoly K n) (q : SinglePoly K n) :
    leftDeriv c (liftRight q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [liftRight, leftDeriv_C]
  | add p1 p2 h1 h2 =>
    rw [map_add, leftDeriv_add, h1, h2, add_zero]
  | mul_X p j hp =>
    rw [map_mul, leftDeriv_mul, hp, zero_mul, add_zero]
    have hX : leftDeriv c (liftRight (MvPolynomial.X j)) = 0 := by
      simp [leftDeriv, liftRight]
    rw [hX, mul_zero]

lemma leftDeriv_liftLeft (c : Fin n → SinglePoly K n) (p : SinglePoly K n) :
    leftDeriv c (liftLeft p) = liftLeft (∑ i : Fin n, c i * MvPolynomial.pderiv i p) := by
  rw [leftDeriv, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_mul]
  congr 1
  exact MvPolynomial.pderiv_rename Sum.inl_injective i p

lemma leftDeriv_innerProdPoly (c : Fin n → SinglePoly K n) :
    leftDeriv c (innerProdPoly K n) =
      ∑ i : Fin n, liftLeft (c i) * MvPolynomial.X (Sum.inr i) := by
  unfold leftDeriv innerProdPoly
  have hterm : ∀ i : Fin n,
      MvPolynomial.pderiv (Sum.inl i)
        (∑ j : Fin n, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) : JointPoly K n) =
        MvPolynomial.X (Sum.inr i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by simp)]
      ring
    · intro j _ hji
      rw [MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by simp [hji]),
        MvPolynomial.pderiv_X_of_ne (by simp)]
      ring
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine Finset.sum_congr rfl fun i _ => by rw [hterm i]

lemma innerProdPoly_not_dvd_leftDeriv (c : Fin n → SinglePoly K n)
    (hnonprop : ∃ i j : Fin n, c i * MvPolynomial.X j ≠ c j * MvPolynomial.X i) :
    ¬ (innerProdPoly K n ∣ leftDeriv c (innerProdPoly K n)) := by
  rcases hnonprop with ⟨i0, j0, hne⟩
  have hij : i0 ≠ j0 := by
    intro h
    subst h
    exact hne rfl
  let ψ : JointPoly K n →ₐ[K] SinglePoly K n :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k =>
      if k = i0 then MvPolynomial.X j0
      else if k = j0 then -MvPolynomial.X i0
      else 0)
  have hψ_left : ∀ p : SinglePoly K n, ψ (liftLeft p) = p := by
    intro p
    rw [liftLeft]
    dsimp only [ψ]
    rw [MvPolynomial.aeval_rename]
    have hcomp : (Sum.elim (MvPolynomial.X (R := K))
        (fun k : Fin n => if k = i0 then MvPolynomial.X j0 else if k = j0 then -MvPolynomial.X i0 else 0)) ∘
        Sum.inl = MvPolynomial.X := rfl
    rw [hcomp, MvPolynomial.aeval_X_left]
    rfl
  have hψ_ip : ψ (innerProdPoly K n) = 0 := by
    unfold innerProdPoly
    rw [map_sum]
    have hsum : ∀ k : Fin n,
        ψ (MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k)) =
          if k = i0 then MvPolynomial.X i0 * MvPolynomial.X j0
          else if k = j0 then -(MvPolynomial.X j0 * MvPolynomial.X i0)
          else 0 := by
      intro k
      by_cases h1 : k = i0
      · subst h1; simp [ψ]
      · by_cases h2 : k = j0
        · subst h2; simp [ψ, h1]
        · simp [ψ, h1, h2]
    simp_rw [hsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hj0_mem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hj0_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j0,
        (if k = i0 then MvPolynomial.X i0 * MvPolynomial.X j0
         else if k = j0 then -(MvPolynomial.X j0 * MvPolynomial.X i0)
         else (0 : SinglePoly K n)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k ≠ j0 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]
    ring
  have hψ_D : ψ (leftDeriv c (innerProdPoly K n)) =
      c i0 * MvPolynomial.X j0 - c j0 * MvPolynomial.X i0 := by
    rw [leftDeriv_innerProdPoly, map_sum]
    have hterm : ∀ k : Fin n,
        ψ (liftLeft (c k) * MvPolynomial.X (Sum.inr k)) =
          if k = i0 then c i0 * MvPolynomial.X j0
          else if k = j0 then -(c j0 * MvPolynomial.X i0)
          else 0 := by
      intro k
      rw [map_mul, hψ_left]
      by_cases h1 : k = i0
      · subst h1; simp [ψ]
      · by_cases h2 : k = j0
        · subst h2; simp [ψ, h1]
        · simp [ψ, h1, h2]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hj0_mem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j0⟩
    rw [← Finset.add_sum_erase _ _ hj0_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i0).erase j0,
        (if k = i0 then c i0 * MvPolynomial.X j0
         else if k = j0 then -(c j0 * MvPolynomial.X i0)
         else (0 : SinglePoly K n)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k ≠ j0 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij.symm]
    ring
  rintro ⟨q, hq⟩
  have h0 := congrArg ψ hq
  rw [map_mul, hψ_ip, zero_mul, hψ_D] at h0
  exact hne (sub_eq_zero.mp h0)

lemma eq_zero_of_leftDeriv_eq_zero_of_dvd [CharZero K] (hn : 2 ≤ n)
    (c : Fin n → SinglePoly K n)
    (hndvd : ¬ (innerProdPoly K n ∣ leftDeriv c (innerProdPoly K n)))
    (Φ : JointPoly K n) (hD : leftDeriv c Φ = 0) (hdvd : innerProdPoly K n ∣ Φ) :
    Φ = 0 := by
  classical
  by_contra hΦ0
  set d := (asUniY0 (K := K) hn Φ).natDegree
  have hbound : ∀ k : ℕ, innerProdPoly K n ^ k ∣ Φ → k ≤ d := by
    intro k hk
    rcases hk with ⟨q, hq⟩
    have hq0 : asUniY0 (K := K) hn q ≠ 0 := by
      intro hq0
      apply hΦ0
      rw [hq]
      have hq' : q = 0 := (asUniY0 (K := K) hn).injective (by rw [hq0, map_zero])
      rw [hq', mul_zero]
    have hp0 : asUniY0 (K := K) hn (innerProdPoly K n) ^ k ≠ 0 :=
      pow_ne_zero k (asUniY0_innerProdPoly_ne_zero (K := K) hn)
    have hdeg : (asUniY0 (K := K) hn Φ).natDegree =
        (asUniY0 (K := K) hn (innerProdPoly K n) ^ k).natDegree +
          (asUniY0 (K := K) hn q).natDegree := by
      rw [hq, map_mul, map_pow, Polynomial.natDegree_mul hp0 hq0]
    rw [Polynomial.natDegree_pow, asUniY0_innerProdPoly_natDegree (K := K) hn, mul_one] at hdeg
    omega
  let m := Nat.findGreatest (fun k => innerProdPoly K n ^ k ∣ Φ) d
  have h1le : 1 ≤ d := hbound 1 (by simpa using hdvd)
  have hm_ge : 1 ≤ m := Nat.le_findGreatest h1le (by simpa using hdvd)
  have hm_dvd : innerProdPoly K n ^ m ∣ Φ :=
    Nat.findGreatest_spec (P := fun k => innerProdPoly K n ^ k ∣ Φ) (m := 0) (Nat.zero_le d)
      (by rw [pow_zero]; exact one_dvd Φ)
  have hm_max : ¬ (innerProdPoly K n ^ (m + 1) ∣ Φ) := by
    intro hnext
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (hbound (m + 1) hnext) hnext
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hm'] at hm_dvd hm_max
  rcases hm_dvd with ⟨R', hR'⟩
  have hR'_ndvd : ¬ (innerProdPoly K n ∣ R') := by
    rintro ⟨Q, rfl⟩
    apply hm_max
    refine ⟨Q, ?_⟩
    rw [hR']
    ring
  have hD0 : leftDeriv c (innerProdPoly K n ^ (m' + 1) * R') = 0 := by
    rw [← hR', hD]
  rw [leftDeriv_mul, leftDeriv_pow_succ] at hD0
  have hfac : innerProdPoly K n ^ m' *
      (innerProdPoly K n * leftDeriv c R' +
        ((m' + 1 : ℕ) : JointPoly K n) * leftDeriv c (innerProdPoly K n) * R') = 0 := by
    calc
      innerProdPoly K n ^ m' *
          (innerProdPoly K n * leftDeriv c R' +
            ((m' + 1 : ℕ) : JointPoly K n) * leftDeriv c (innerProdPoly K n) * R')
          = innerProdPoly K n ^ (m' + 1) * leftDeriv c R' +
              ((m' + 1 : ℕ) : JointPoly K n) * innerProdPoly K n ^ m' *
                leftDeriv c (innerProdPoly K n) * R' := by ring
      _ = 0 := hD0
  have hpow_ne : innerProdPoly K n ^ m' ≠ 0 :=
    pow_ne_zero m' (innerProdPoly_ne_zero (K := K) hn)
  have hinner : innerProdPoly K n * leftDeriv c R' +
      ((m' + 1 : ℕ) : JointPoly K n) * leftDeriv c (innerProdPoly K n) * R' = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpow_ne
  have hm1_ne : ((m' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
  have hdvd_prod : innerProdPoly K n ∣ leftDeriv c (innerProdPoly K n) * R' := by
    refine ⟨-(MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * leftDeriv c R'), ?_⟩
    have hmul : ((m' + 1 : ℕ) : JointPoly K n) * (leftDeriv c (innerProdPoly K n) * R') =
        -(innerProdPoly K n * leftDeriv c R') := by
      have h1 : ((m' + 1 : ℕ) : JointPoly K n) * (leftDeriv c (innerProdPoly K n) * R') =
          ((m' + 1 : ℕ) : JointPoly K n) * leftDeriv c (innerProdPoly K n) * R' := by ring
      rw [h1]
      exact eq_neg_of_add_eq_zero_right hinner
    have hC_eq : MvPolynomial.C (((m' + 1 : ℕ) : K)) = ((m' + 1 : ℕ) : JointPoly K n) := by simp
    have hinv : MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * ((m' + 1 : ℕ) : JointPoly K n) = 1 := by
      rw [← hC_eq, ← map_mul, inv_mul_cancel₀ hm1_ne, map_one]
    calc
      leftDeriv c (innerProdPoly K n) * R'
          = (MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * ((m' + 1 : ℕ) : JointPoly K n)) *
              (leftDeriv c (innerProdPoly K n) * R') := by rw [hinv, one_mul]
      _ = MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) *
            (((m' + 1 : ℕ) : JointPoly K n) * (leftDeriv c (innerProdPoly K n) * R')) := by ring
      _ = MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * (-(innerProdPoly K n * leftDeriv c R')) := by
            rw [hmul]
      _ = innerProdPoly K n * -(MvPolynomial.C (((m' + 1 : ℕ) : K)⁻¹) * leftDeriv c R') := by ring
  rcases innerProdPoly_prime (K := K) hn _ _ hdvd_prod with h1 | h2
  · exact hndvd h1
  · exact hR'_ndvd h2

lemma leftDeriv_aeval_zero {r : ℕ} (c : Fin n → SinglePoly K n) (hist : Fin r → JointPoly K n)
    (hkill : ∀ k : Fin r, leftDeriv c (hist k) = 0) (P : MvPolynomial (Fin r) K) :
    leftDeriv c (MvPolynomial.aeval hist P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [leftDeriv_C]
  | add p1 p2 h1 h2 => rw [map_add, leftDeriv_add, h1, h2, add_zero]
  | mul_X p k hp =>
    rw [map_mul, leftDeriv_mul, hp, zero_mul, add_zero, MvPolynomial.aeval_X, hkill k, mul_zero]

lemma not_dvd_of_few_alice [CharZero K] (hn : 2 ≤ n) {r : ℕ}
    (who : Fin r → Party) (hist : Fin r → JointPoly K n)
    (hinv : ∀ k : Fin r,
      match who k with
      | .alice => ∃ p : SinglePoly K n, hist k = liftLeft p
      | .bob => ∃ q : SinglePoly K n, hist k = liftRight q)
    (ha : (Finset.univ.filter fun k : Fin r => who k = .alice).card < n)
    (test : MvPolynomial (Fin r) K)
    (hne : MvPolynomial.aeval hist test ≠ 0) :
    ¬ (innerProdPoly K n ∣ MvPolynomial.aeval hist test) := by
  classical
  let S := { k : Fin r // who k = .alice }
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hcard : Fintype.card S < n := by
    simpa [S, Fintype.card_subtype] using ha
  have hA : ∀ s : S, ∃ p : SinglePoly K n, hist s.1 = liftLeft p := by
    intro s
    have hk := hinv s.1
    rw [s.2] at hk
    exact hk
  choose pA hpA using hA
  let msgs : Fin (Fintype.card S) → SinglePoly K n := fun j => pA (e.symm j)
  rcases exists_nonradial_kernel_vec (K := K) hn hcard msgs with ⟨c, hcker, hnonprop⟩
  have hkill : ∀ k : Fin r, leftDeriv c (hist k) = 0 := by
    intro k
    cases hwk : who k with
    | bob =>
      have hk := hinv k
      rw [hwk] at hk
      rcases hk with ⟨q, hq⟩
      rw [hq, leftDeriv_liftRight]
    | alice =>
      let s : S := ⟨k, hwk⟩
      have hhs : hist k = liftLeft (msgs (e s)) := by
        simpa [msgs, s] using hpA s
      rw [hhs, leftDeriv_liftLeft, hcker (e s), map_zero]
  have hD := leftDeriv_aeval_zero c hist hkill test
  have hndvd := innerProdPoly_not_dvd_leftDeriv c hnonprop
  intro hdvd
  exact hne (eq_zero_of_leftDeriv_eq_zero_of_dvd hn c hndvd _ hD hdvd)

theorem not_dvd_of_short_transcript [CharZero K] (hn : 2 ≤ n) {r : ℕ} (hr : r < 2 * n)
    (who : Fin r → Party) (hist : Fin r → JointPoly K n)
    (hinv : ∀ k : Fin r,
      match who k with
      | .alice => ∃ p : SinglePoly K n, hist k = liftLeft p
      | .bob => ∃ q : SinglePoly K n, hist k = liftRight q)
    (test : MvPolynomial (Fin r) K)
    (hne : MvPolynomial.aeval hist test ≠ 0) :
    ¬ (innerProdPoly K n ∣ MvPolynomial.aeval hist test) := by
  have hsplit : (Finset.univ.filter fun k : Fin r => who k = .alice).card +
      (Finset.univ.filter fun k : Fin r => who k = .bob).card = r := by
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin r => who k = .alice)
        (Finset.univ.filter fun k : Fin r => who k = .bob) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      rw [h1] at h2
      cases h2
    have hunion : (Finset.univ.filter fun k : Fin r => who k = .alice) ∪
        (Finset.univ.filter fun k : Fin r => who k = .bob) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases who k <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases ha : (Finset.univ.filter fun k : Fin r => who k = .alice).card < n
  · exact not_dvd_of_few_alice hn who hist hinv ha test hne
  · have hb : (Finset.univ.filter fun k : Fin r => who k = .bob).card < n := by omega
    let swapParty : Party → Party := fun p => match p with | .alice => .bob | .bob => .alice
    let who' : Fin r → Party := fun k => swapParty (who k)
    let hist' : Fin r → JointPoly K n := fun k => flipParties (K := K) (hist k)
    have hinv' : ∀ k : Fin r,
        match who' k with
        | .alice => ∃ p : SinglePoly K n, hist' k = liftLeft p
        | .bob => ∃ q : SinglePoly K n, hist' k = liftRight q := by
      intro k
      have hk := hinv k
      dsimp only [who', swapParty]
      cases hwk : who k with
      | alice =>
        rw [hwk] at hk
        rcases hk with ⟨p, hp⟩
        exact ⟨p, by simp [hist', hp, flipParties_liftLeft]⟩
      | bob =>
        rw [hwk] at hk
        rcases hk with ⟨q, hq⟩
        exact ⟨q, by simp [hist', hq, flipParties_liftRight]⟩
    have ha' : (Finset.univ.filter fun k : Fin r => who' k = .alice).card < n := by
      have heq : (Finset.univ.filter fun k : Fin r => who' k = .alice) =
          Finset.univ.filter fun k : Fin r => who k = .bob := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, who', swapParty]
        cases who k <;> simp
      rw [heq]
      exact hb
    have haeval_flip : ∀ P : MvPolynomial (Fin r) K,
        MvPolynomial.aeval hist' P = flipParties (K := K) (MvPolynomial.aeval hist P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.aeval_C, AlgEquiv.commutes]
      | add p1 p2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
      | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hne' : MvPolynomial.aeval hist' test ≠ 0 := by
      rw [haeval_flip test]
      intro h0
      exact hne ((flipParties (K := K)).injective (by rw [h0, map_zero]))
    have hndvd' := not_dvd_of_few_alice hn who' hist' hinv' ha' test hne'
    intro hdvd
    apply hndvd'
    rw [haeval_flip test]
    rcases hdvd with ⟨q, hq⟩
    refine ⟨flipParties (K := K) q, ?_⟩
    have h1 := congrArg (flipParties (K := K)) hq
    rw [map_mul, flipParties_innerProdPoly] at h1
    exact h1

end DerivationKernel

theorem exists_avoiding_zero_point [Infinite K] {n : ℕ} (hn : 2 ≤ n)
    (polys : List (JointPoly K n))
    (hndvd : ∀ Φ ∈ polys, ¬ (innerProdPoly K n ∣ Φ)) :
    ∃ x y : Fin n → K,
      (∑ i : Fin n, x i * y i) = 0 ∧
      x (coord0 hn) ≠ 0 ∧
      ∀ Φ ∈ polys, MvPolynomial.eval (Sum.elim x y) Φ ≠ 0 := by
  let Ψ : JointPoly K n := MvPolynomial.X (Sum.inl (coord0 hn)) * polys.prod
  have hΨ : ¬ (innerProdPoly K n ∣ Ψ) := by
    have hprod_ndvd : ∀ l : List (JointPoly K n),
        (∀ Φ ∈ l, ¬ (innerProdPoly K n ∣ Φ)) → ¬ (innerProdPoly K n ∣ l.prod) := by
      intro l hl
      induction l with
      | nil =>
        intro h1
        exact innerProdPoly_not_dvd_X0 (K := K) hn (dvd_trans h1 (one_dvd _))
      | cons a tl ih =>
        intro hdiv
        rw [List.prod_cons] at hdiv
        rcases innerProdPoly_prime (K := K) hn a tl.prod hdiv with h1 | h2
        · exact hl a (by simp) h1
        · exact ih (fun Φ hΦ => hl Φ (by simp [hΦ])) h2
    intro hdiv
    rcases innerProdPoly_prime (K := K) hn _ _ hdiv with h1 | h2
    · exact innerProdPoly_not_dvd_X0 (K := K) hn h1
    · exact hprod_ndvd polys hndvd h2
  have hex : ∃ x y : Fin n → K,
      (∑ i : Fin n, x i * y i) = 0 ∧ MvPolynomial.eval (Sum.elim x y) Ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΨ (innerProdPoly_dvd_of_vanish hn Ψ hall)
  rcases hex with ⟨x, y, hip, hΨne⟩
  refine ⟨x, y, hip, ?_, ?_⟩
  · intro hx0
    apply hΨne
    simp [Ψ, hx0]
  · intro Φ hΦ hΦ0
    apply hΨne
    have hprod0 : MvPolynomial.eval (Sum.elim x y) polys.prod = 0 := by
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨Φ, hΦ, hΦ0⟩)
    simp [Ψ, hprod0]

noncomputable def slicePoly {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → K) (Φ : JointPoly K n) :
    Polynomial K :=
  MvPolynomial.aeval
    (Sum.elim (fun i => Polynomial.C (x i))
      (fun i => if i = coord0 hn then Polynomial.C (y i) + Polynomial.X else Polynomial.C (y i)))
    Φ

lemma eval_slicePoly {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → K) (Φ : JointPoly K n) (t : K) :
    (slicePoly hn x y Φ).eval t =
      MvPolynomial.eval (Sum.elim x (Function.update y (coord0 hn) (y (coord0 hn) + t))) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [slicePoly, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [slicePoly, map_add, Polynomial.eval_add, ← slicePoly, ← slicePoly, hp, hq, map_add]
  | mul_X p v hp =>
    rw [slicePoly, map_mul, Polynomial.eval_mul, ← slicePoly, hp, map_mul]
    congr 1
    rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    cases v with
    | inl i =>
      simp only [Sum.elim_inl, Polynomial.eval_C]
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i = coord0 hn
      · subst hi
        simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          Function.update_self]
      · simp only [hi, ↓reduceIte, Polynomial.eval_C, Function.update_of_ne hi]

lemma eval_aeval_joint {n r : ℕ} (z : JointVar n → K)
    (hist : Fin r → JointPoly K n) (P : MvPolynomial (Fin r) K) :
    MvPolynomial.eval z (MvPolynomial.aeval hist P) =
      MvPolynomial.eval (fun k => MvPolynomial.eval z (hist k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp]

lemma fin_snoc_eval {n r : ℕ} (z : JointVar n → K)
    (hist : Fin r → JointPoly K n) (mPoly : JointPoly K n) :
    (fun i : Fin (r + 1) => MvPolynomial.eval z (Fin.snoc (α := fun _ => JointPoly K n) hist mPoly i)) =
      Fin.snoc (α := fun _ => K) (fun j : Fin r => MvPolynomial.eval z (hist j))
        (MvPolynomial.eval z mPoly) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_castSucc]

end FieldBase

end Core

open Core

/-! ### Part 2: Helper lemmas on `foldl max` and lower bounds for `n >= 2` and `n = 1` -/

lemma le_foldl_max (l : List ℕ) (acc : ℕ) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a tl ih =>
    have h := ih (max acc a)
    refine ⟨le_trans (le_max_left acc a) h.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right acc x) h.1
    · exact h.2 x hmem

lemma realTree_depth_le_cost {n : ℕ} (P : ProbRealProtocol n)
    (e : ℝ × RealTree n 0) (he : e ∈ P.support) :
    e.2.depth ≤ P.cost :=
  (le_foldl_max (P.support.map fun entry => entry.2.depth) 0).2 _
    (List.mem_map.mpr ⟨e, he, rfl⟩)

lemma complexTree_depth_le_cost {n : ℕ} (P : ProbComplexProtocol n)
    (e : ℝ × ComplexTree n 0) (he : e ∈ P.support) :
    e.2.depth ≤ P.cost :=
  (le_foldl_max (P.support.map fun entry => entry.2.depth) 0).2 _
    (List.mem_map.mpr ⟨e, he, rfl⟩)

/-! #### Real lower bound: `n = 1` rectangle argument and `n >= 2` derivation argument -/

lemma realTree_depth_zero_const {n r : ℕ} (T : RealTree n r) (hd : T.depth = 0) :
    ∃ b : Bool, ∀ x y h, T.eval x y h = b := by
  cases T with
  | leaf out => exact ⟨out, fun _ _ _ => rfl⟩
  | branch _ _ _ _ _ _ =>
    simp [RealTree.depth] at hd

lemma realTree_depth_le_one_sep (T : RealTree 1 0) (hd : T.depth ≤ 1) :
    (∀ x y1 y2, T.eval x y1 Fin.elim0 = T.eval x y2 Fin.elim0) ∨
    (∀ x1 x2 y, T.eval x1 y Fin.elim0 = T.eval x2 y Fin.elim0) := by
  cases T with
  | leaf out =>
    left
    intro _ _ _; rfl
  | branch sender msg test neg zero pos =>
    have h0 : neg.depth = 0 ∧ zero.depth = 0 ∧ pos.depth = 0 := by
      simp [RealTree.depth] at hd
      omega
    rcases realTree_depth_zero_const neg h0.1 with ⟨b1, hb1⟩
    rcases realTree_depth_zero_const zero h0.2.1 with ⟨b2, hb2⟩
    rcases realTree_depth_zero_const pos h0.2.2 with ⟨b3, hb3⟩
    cases sender with
    | alice =>
      left
      intro x y1 y2
      simp only [RealTree.eval, hb1, hb2, hb3]
    | bob =>
      right
      intro x1 x2 y
      simp only [RealTree.eval, hb1, hb2, hb3]

lemma filter_sum_four_point (L : List (ℝ × RealTree 1 0))
    (hdepth : ∀ e ∈ L, e.2.depth ≤ 1)
    (xp xm yp ym : Fin 1 → ℝ) :
    ((L.filter fun e => e.2.eval xp ym Fin.elim0).map Prod.fst).sum +
      ((L.filter fun e => e.2.eval xm yp Fin.elim0).map Prod.fst).sum =
    ((L.filter fun e => e.2.eval xp yp Fin.elim0).map Prod.fst).sum +
      ((L.filter fun e => e.2.eval xm ym Fin.elim0).map Prod.fst).sum := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    have htl := ih (fun a ha => hdepth a (List.mem_cons_of_mem e ha))
    have hsep := realTree_depth_le_one_sep e.2 (hdepth e (List.mem_cons_self ..))
    rcases hsep with hA | hB
    · have h1 := hA xp ym yp
      have h2 := hA xm yp ym
      simp only [List.filter_cons, h1, h2]
      cases e.2.eval xp yp Fin.elim0 <;> cases e.2.eval xm ym Fin.elim0 <;>
        simp <;> linarith
    · have h1 := hB xp xm ym
      have h2 := hB xm xp yp
      simp only [List.filter_cons, h1, h2]
      cases e.2.eval xm ym Fin.elim0 <;> cases e.2.eval xp yp Fin.elim0 <;>
        simp <;> linarith

lemma real_ip_lower_bound_one (P : ProbRealProtocol 1) (hrec : P.Recognizes (RealIPSet 1)) :
    2 ≤ P.cost := by
  by_contra hlt
  have hle1 : P.cost ≤ 1 := by omega
  have hdepth : ∀ e ∈ P.support, e.2.depth ≤ 1 := fun e he =>
    le_trans (realTree_depth_le_cost P e he) hle1
  let xp : Fin 1 → ℝ := fun _ => 1
  let xm : Fin 1 → ℝ := fun _ => -1
  let yp : Fin 1 → ℝ := fun _ => 1
  let ym : Fin 1 → ℝ := fun _ => -1
  have h4 : P.acceptProb xp ym + P.acceptProb xm yp =
      P.acceptProb xp yp + P.acceptProb xm ym :=
    filter_sum_four_point P.support hdepth xp xm yp ym
  have hyes1 : RealIPSet 1 xp ym := by simp [RealIPSet, xp, ym]
  have hyes2 : RealIPSet 1 xm yp := by simp [RealIPSet, xm, yp]
  have hno1 : ¬ RealIPSet 1 xp yp := by simp [RealIPSet, xp, yp]
  have hno2 : ¬ RealIPSet 1 xm ym := by simp [RealIPSet, xm, ym]
  have h1 := (hrec xp ym).1 hyes1
  have h2 := (hrec xm yp).1 hyes2
  have h3 := (hrec xp yp).2 hno1
  have h4' := (hrec xm ym).2 hno2
  linarith

noncomputable def liftMsg {K : Type*} [Field K] {n : ℕ}
    (sender : Party) (msg : SinglePoly K n) : JointPoly K n :=
  match sender with
  | .alice => liftLeft msg
  | .bob => liftRight msg

noncomputable def nodeTestsR {n r : ℕ} :
    RealTree n r → (Fin r → JointPoly ℝ n) → List (JointPoly ℝ n)
  | .leaf _, _ => []
  | .branch sender msg test neg zero pos, hist =>
    let mPoly : JointPoly ℝ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly _ n := Fin.snoc hist mPoly
    let Φ := MvPolynomial.aeval hist' test
    Φ :: (nodeTestsR neg hist' ++ nodeTestsR zero hist' ++ nodeTestsR pos hist')

lemma nodeTestsR_not_dvd {n r : ℕ} (hn : 2 ≤ n) (T : RealTree n r)
    (hdepth : r + T.depth < 2 * n)
    (who : Fin r → Party) (hist : Fin r → JointPoly ℝ n)
    (hinv : ∀ k : Fin r,
      match who k with
      | .alice => ∃ p : SinglePoly ℝ n, hist k = liftLeft p
      | .bob => ∃ q : SinglePoly ℝ n, hist k = liftRight q) :
    ∀ Φ ∈ nodeTestsR T hist, Φ = 0 ∨ ¬ (innerProdPoly ℝ n ∣ Φ) := by
  induction T with
  | leaf _ =>
    intro Φ hΦ
    simp [nodeTestsR] at hΦ
  | @branch r sender msg test neg zero pos ih_neg ih_zero ih_pos =>
    intro Φ hΦ
    have hcost : (RealTree.branch sender msg test neg zero pos).depth =
        1 + max neg.depth (max zero.depth pos.depth) := rfl
    have h1 : r + 1 + neg.depth < 2 * n := by omega
    have h2 : r + 1 + zero.depth < 2 * n := by omega
    have h3 : r + 1 + pos.depth < 2 * n := by omega
    let mPoly : JointPoly ℝ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly ℝ n := Fin.snoc hist mPoly
    let who' : Fin (r + 1) → Party := Fin.snoc who sender
    have hinv' : ∀ k : Fin (r + 1),
        match who' k with
        | .alice => ∃ p : SinglePoly ℝ n, hist' k = liftLeft p
        | .bob => ∃ q : SinglePoly ℝ n, hist' k = liftRight q := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [who', hist', Fin.snoc_last]
        cases sender <;> exact ⟨msg, rfl⟩
      · intro j
        simp only [who', hist', Fin.snoc_castSucc]
        exact hinv j
    rw [nodeTestsR.eq_def] at hΦ
    dsimp only at hΦ
    rcases List.mem_cons.mp hΦ with rfl | htail
    · by_cases h0 : MvPolynomial.aeval hist' test = 0
      · exact Or.inl h0
      · exact Or.inr (not_dvd_of_short_transcript hn (by omega) who' hist' hinv' test h0)
    · rw [List.mem_append, List.mem_append] at htail
      rcases htail with (ha | hb) | hc
      · exact ih_neg h1 who' hist' hinv' Φ ha
      · exact ih_zero h2 who' hist' hinv' Φ hb
      · exact ih_pos h3 who' hist' hinv' Φ hc

lemma realTree_eval_eq_of_same_sign {n r : ℕ} (T : RealTree n r)
    (x y x' y' : Fin n → ℝ) (hist : Fin r → JointPoly ℝ n)
    (hsame : ∀ Φ ∈ nodeTestsR T hist,
      (MvPolynomial.eval (Sum.elim x' y') Φ < 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ < 0) ∧
      (MvPolynomial.eval (Sum.elim x' y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0)) :
    T.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k)) =
      T.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist k)) := by
  induction T with
  | leaf _ => rfl
  | @branch r sender msg test neg zero pos ih_neg ih_zero ih_pos =>
    let mPoly : JointPoly ℝ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly ℝ n := Fin.snoc hist mPoly
    let Φ : JointPoly ℝ n := MvPolynomial.aeval hist' test
    rw [nodeTestsR.eq_def] at hsame
    dsimp only at hsame
    have hΦsame := hsame Φ (List.mem_cons_self ..)
    have hneg_same : ∀ ψ ∈ nodeTestsR neg hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hψ)))
    have hzero_same : ∀ ψ ∈ nodeTestsR zero hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hψ)))
    have hpos_same : ∀ ψ ∈ nodeTestsR pos hist',
        (MvPolynomial.eval (Sum.elim x' y') ψ < 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ < 0) ∧
        (MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0) :=
      fun ψ hψ => hsame ψ (List.mem_cons_of_mem _ (List.mem_append_right _ hψ))
    have hh1 : Fin.snoc (α := fun _ => ℝ) (fun k => MvPolynomial.eval (Sum.elim x y) (hist k))
        (MvPolynomial.eval (Sum.elim x y) mPoly) =
        (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) := (fin_snoc_eval _ hist mPoly).symm
    have hh2 : Fin.snoc (α := fun _ => ℝ) (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k))
        (MvPolynomial.eval (Sum.elim x' y') mPoly) =
        (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) := (fin_snoc_eval _ hist mPoly).symm
    have ht1 : MvPolynomial.eval (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) test =
        MvPolynomial.eval (Sum.elim x y) Φ := (eval_aeval_joint _ hist' test).symm
    have ht2 : MvPolynomial.eval (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) test =
        MvPolynomial.eval (Sum.elim x' y') Φ := (eval_aeval_joint _ hist' test).symm
    have hstep : RealTree.eval (.branch sender msg test neg zero pos) x' y'
        (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k)) =
        (if MvPolynomial.eval (Sum.elim x' y') Φ < 0 then
          neg.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k))
         else if MvPolynomial.eval (Sum.elim x' y') Φ = 0 then
          zero.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k))
         else pos.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k))) := by
      cases sender with
      | alice =>
        rw [RealTree.eval]
        have hval : MvPolynomial.eval x' msg = MvPolynomial.eval (Sum.elim x' y') mPoly := by
          simp [mPoly, liftMsg, eval_liftLeft]
        rw [hval, hh2, ht2]
      | bob =>
        rw [RealTree.eval]
        have hval : MvPolynomial.eval y' msg = MvPolynomial.eval (Sum.elim x' y') mPoly := by
          simp [mPoly, liftMsg, eval_liftRight]
        rw [hval, hh2, ht2]
    have hstep0 : RealTree.eval (.branch sender msg test neg zero pos) x y
        (fun k => MvPolynomial.eval (Sum.elim x y) (hist k)) =
        (if MvPolynomial.eval (Sum.elim x y) Φ < 0 then
          neg.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k))
         else if MvPolynomial.eval (Sum.elim x y) Φ = 0 then
          zero.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k))
         else pos.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k))) := by
      cases sender with
      | alice =>
        rw [RealTree.eval]
        have hval : MvPolynomial.eval x msg = MvPolynomial.eval (Sum.elim x y) mPoly := by
          simp [mPoly, liftMsg, eval_liftLeft]
        rw [hval, hh1, ht1]
      | bob =>
        rw [RealTree.eval]
        have hval : MvPolynomial.eval y msg = MvPolynomial.eval (Sum.elim x y) mPoly := by
          simp [mPoly, liftMsg, eval_liftRight]
        rw [hval, hh1, ht1]
    rw [hstep, hstep0]
    by_cases h1 : MvPolynomial.eval (Sum.elim x y) Φ < 0
    · have h1' : MvPolynomial.eval (Sum.elim x' y') Φ < 0 := hΦsame.1.mpr h1
      simp only [h1, h1', ↓reduceIte]
      exact ih_neg hist' hneg_same
    · have h1' : ¬ (MvPolynomial.eval (Sum.elim x' y') Φ < 0) := fun h => h1 (hΦsame.1.mp h)
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : MvPolynomial.eval (Sum.elim x y) Φ = 0
      · have h2' : MvPolynomial.eval (Sum.elim x' y') Φ = 0 := hΦsame.2.mpr h2
        simp only [h2, h2', ↓reduceIte]
        exact ih_zero hist' hzero_same
      · have h2' : MvPolynomial.eval (Sum.elim x' y') Φ ≠ 0 := fun h => h2 (hΦsame.2.mp h)
        simp only [h2, h2', ↓reduceIte]
        exact ih_pos hist' hpos_same

lemma exists_radius_same_sign (q : Polynomial ℝ) (h0 : q.eval 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      (q.eval t < 0 ↔ q.eval 0 < 0) ∧ (q.eval t = 0 ↔ q.eval 0 = 0) := by
  have hcont : ContinuousAt (fun t => q.eval t) 0 := q.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont |q.eval 0| (abs_pos.mpr h0) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hdist : |q.eval t - q.eval 0| < |q.eval 0| := by
    have := hball (by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq] using this
  constructor
  · constructor <;> intro h <;> rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact hneg
    · rw [abs_of_pos hpos] at hdist
      linarith [(abs_lt.mp hdist).1]
    · rw [abs_of_neg hneg] at hdist
      linarith [(abs_lt.mp hdist).2]
    · exact absurd h (not_lt_of_ge (le_of_lt hpos))
  · constructor
    · intro hqt
      rw [hqt, zero_sub, abs_neg] at hdist
      exact absurd hdist (lt_irrefl _)
    · intro hq0
      exact absurd hq0 h0

lemma exists_radius_same_sign_list (qs : List (Polynomial ℝ))
    (h0 : ∀ q ∈ qs, q.eval 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ qs, ∀ t : ℝ, |t| < δ →
      (q.eval t < 0 ↔ q.eval 0 < 0) ∧ (q.eval t = 0 ↔ q.eval 0 = 0) := by
  induction qs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons q tl ih =>
    rcases exists_radius_same_sign q (h0 q (by simp)) with ⟨δ1, hδ1, hq1⟩
    rcases ih (fun r hr => h0 r (by simp [hr])) with ⟨δ2, hδ2, htl⟩
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr t ht => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hq1 t (lt_of_lt_of_le ht (min_le_left _ _))
    · exact htl r hmem t (lt_of_lt_of_le ht (min_le_right _ _))

lemma real_ip_lower_bound_ge_two (n : ℕ) (hn : 2 ≤ n) (P : ProbRealProtocol n)
    (hrec : P.Recognizes (RealIPSet n)) :
    2 * n ≤ P.cost := by
  classical
  by_contra hlt
  push Not at hlt
  let allTests : List (JointPoly ℝ n) :=
    (P.support.map fun e => nodeTestsR e.2 Fin.elim0).flatten
  have hall : ∀ Φ ∈ allTests, Φ = 0 ∨ ¬ (innerProdPoly ℝ n ∣ Φ) := by
    intro Φ hΦ
    rw [List.mem_flatten] at hΦ
    rcases hΦ with ⟨L, hL, hΦL⟩
    rw [List.mem_map] at hL
    rcases hL with ⟨e, he, rfl⟩
    have hcost : 0 + e.2.depth < 2 * n := by
      have := realTree_depth_le_cost P e he
      omega
    exact nodeTestsR_not_dvd hn e.2 hcost Fin.elim0 Fin.elim0 (fun k => k.elim0) Φ hΦL
  let nzTests : List (JointPoly ℝ n) := allTests.filter fun Φ => decide (Φ ≠ 0)
  have hnz_ndvd : ∀ Φ ∈ nzTests, ¬ (innerProdPoly ℝ n ∣ Φ) := by
    intro Φ hΦ
    have hmem := List.mem_filter.mp hΦ
    exact (hall Φ hmem.1).resolve_left (of_decide_eq_true hmem.2)
  rcases exists_avoiding_zero_point (K := ℝ) hn nzTests hnz_ndvd with ⟨x, y, hip0, hx0, hnz_eval⟩
  let qs : List (Polynomial ℝ) := nzTests.map (slicePoly hn x y)
  have hqs0 : ∀ q ∈ qs, q.eval 0 ≠ 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨Φ, hΦ, rfl⟩
    rw [eval_slicePoly]
    have hupd : Function.update y (coord0 hn) (y (coord0 hn) + 0) = y := by
      simp [Function.update_eq_self]
    rw [hupd]
    exact hnz_eval Φ hΦ
  rcases exists_radius_same_sign_list qs hqs0 with ⟨δ, hδ, hδ_same⟩
  let t : ℝ := if 0 < x (coord0 hn) then δ / 2 else -(δ / 2)
  have ht_abs : |t| < δ := by
    by_cases hxpos : 0 < x (coord0 hn)
    · simp only [t, hxpos, ↓reduceIte, abs_of_pos (half_pos hδ)]
      linarith
    · simp only [t, hxpos, ↓reduceIte, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
  have hxt_pos : 0 < x (coord0 hn) * t := by
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hnot : ¬ (0 < x (coord0 hn)) := not_lt.mpr (le_of_lt hxneg)
      simp only [t, hnot, ↓reduceIte, mul_neg]
      have h1 : x (coord0 hn) * (δ / 2) < 0 := mul_neg_of_neg_of_pos hxneg (half_pos hδ)
      linarith
    · simp only [t, hxpos, ↓reduceIte]
      exact mul_pos hxpos (half_pos hδ)
  let y' : Fin n → ℝ := Function.update y (coord0 hn) (y (coord0 hn) + t)
  have hsame_all : ∀ Φ ∈ allTests,
      (MvPolynomial.eval (Sum.elim x y') Φ < 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ < 0) ∧
      (MvPolynomial.eval (Sum.elim x y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0) := by
    intro Φ hΦ
    by_cases h0 : Φ = 0
    · subst h0; simp
    · have hΦnz : Φ ∈ nzTests := List.mem_filter.mpr ⟨hΦ, decide_eq_true h0⟩
      have hqmem : slicePoly hn x y Φ ∈ qs := List.mem_map.mpr ⟨Φ, hΦnz, rfl⟩
      have hs := hδ_same (slicePoly hn x y Φ) hqmem t ht_abs
      rw [eval_slicePoly, eval_slicePoly] at hs
      have hupd0 : Function.update y (coord0 hn) (y (coord0 hn) + 0) = y := by
        simp [Function.update_eq_self]
      rw [hupd0] at hs
      exact hs
  have hprob : P.acceptProb x y' = P.acceptProb x y := by
    unfold ProbRealProtocol.acceptProb
    congr 2
    refine List.filter_congr fun e he => ?_
    have hrun := realTree_eval_eq_of_same_sign e.2 x y x y' Fin.elim0 fun Φ hΦ =>
      hsame_all Φ (List.mem_flatten.mpr ⟨nodeTestsR e.2 Fin.elim0,
        List.mem_map.mpr ⟨e, he, rfl⟩, hΦ⟩)
    have helim1 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y') (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    have helim2 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y) (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    rw [helim1, helim2] at hrun
    exact hrun
  have hS_yes : RealIPSet n x y := by
    unfold RealIPSet
    rw [hip0]
  have hS_no : ¬ RealIPSet n x y' := by
    unfold RealIPSet
    have hip' : ∑ i : Fin n, x i * y' i = x (coord0 hn) * t := by
      have hdiff : (∑ i : Fin n, x i * y' i) - (∑ i : Fin n, x i * y i) = x (coord0 hn) * t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (coord0 hn)]
        · simp [y', Function.update_self]; ring
        · intro i _ hi; simp [y', Function.update_of_ne hi]
        · exact fun h => absurd (Finset.mem_univ _) h
      linarith
    rw [hip']
    exact not_le.mpr hxt_pos
  have hge := (hrec x y).1 hS_yes
  have hle := (hrec x y').2 hS_no
  rw [hprob] at hle
  linarith

/-- Main theorem (real case): `2 * n` lower bound for every `n >= 1`. -/
theorem real_ip_lower_bound_proof :
    ∀ (n : ℕ), 1 ≤ n → ∀ (P : ProbRealProtocol n), P.Recognizes (RealIPSet n) → 2 * n ≤ P.cost := by
  intro n hn P hrec
  by_cases h1 : n = 1
  · subst h1
    simpa using real_ip_lower_bound_one P hrec
  · exact real_ip_lower_bound_ge_two n (by omega) P hrec

/-! #### Complex lower bound (`n >= 2`) -/

noncomputable def nodeTestsC {n r : ℕ} :
    ComplexTree n r → (Fin r → JointPoly ℂ n) → List (JointPoly ℂ n)
  | .leaf _, _ => []
  | .branch sender msg test zero nonzero, hist =>
    let mPoly : JointPoly ℂ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly _ n := Fin.snoc hist mPoly
    let Φ := MvPolynomial.aeval hist' test
    Φ :: (nodeTestsC zero hist' ++ nodeTestsC nonzero hist')

lemma nodeTestsC_not_dvd {n r : ℕ} (hn : 2 ≤ n) (T : ComplexTree n r)
    (hdepth : r + T.depth < 2 * n)
    (who : Fin r → Party) (hist : Fin r → JointPoly ℂ n)
    (hinv : ∀ k : Fin r,
      match who k with
      | .alice => ∃ p : SinglePoly ℂ n, hist k = liftLeft p
      | .bob => ∃ q : SinglePoly ℂ n, hist k = liftRight q) :
    ∀ Φ ∈ nodeTestsC T hist, Φ = 0 ∨ ¬ (innerProdPoly ℂ n ∣ Φ) := by
  induction T with
  | leaf _ =>
    intro Φ hΦ
    simp [nodeTestsC] at hΦ
  | @branch r sender msg test zero nonzero ih_zero ih_nonzero =>
    intro Φ hΦ
    have hcost : (ComplexTree.branch sender msg test zero nonzero).depth =
        1 + max zero.depth nonzero.depth := rfl
    have h1 : r + 1 + zero.depth < 2 * n := by omega
    have h2 : r + 1 + nonzero.depth < 2 * n := by omega
    let mPoly : JointPoly ℂ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly ℂ n := Fin.snoc hist mPoly
    let who' : Fin (r + 1) → Party := Fin.snoc who sender
    have hinv' : ∀ k : Fin (r + 1),
        match who' k with
        | .alice => ∃ p : SinglePoly ℂ n, hist' k = liftLeft p
        | .bob => ∃ q : SinglePoly ℂ n, hist' k = liftRight q := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [who', hist', Fin.snoc_last]
        cases sender <;> exact ⟨msg, rfl⟩
      · intro j
        simp only [who', hist', Fin.snoc_castSucc]
        exact hinv j
    rw [nodeTestsC.eq_def] at hΦ
    dsimp only at hΦ
    rcases List.mem_cons.mp hΦ with rfl | htail
    · by_cases h0 : MvPolynomial.aeval hist' test = 0
      · exact Or.inl h0
      · exact Or.inr (not_dvd_of_short_transcript hn (by omega) who' hist' hinv' test h0)
    · rw [List.mem_append] at htail
      rcases htail with ha | hb
      · exact ih_zero h1 who' hist' hinv' Φ ha
      · exact ih_nonzero h2 who' hist' hinv' Φ hb

lemma complexTree_eval_eq_of_same_zero {n r : ℕ} (T : ComplexTree n r)
    (x y x' y' : Fin n → ℂ) (hist : Fin r → JointPoly ℂ n)
    (hsame : ∀ Φ ∈ nodeTestsC T hist,
      MvPolynomial.eval (Sum.elim x' y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0) :
    T.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k)) =
      T.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist k)) := by
  induction T with
  | leaf _ => rfl
  | @branch r sender msg test zero nonzero ih_zero ih_nonzero =>
    let mPoly : JointPoly ℂ n := liftMsg sender msg
    let hist' : Fin (r + 1) → JointPoly ℂ n := Fin.snoc hist mPoly
    let Φ : JointPoly ℂ n := MvPolynomial.aeval hist' test
    rw [nodeTestsC.eq_def] at hsame
    dsimp only at hsame
    have hΦsame := hsame Φ (List.mem_cons_self ..)
    have hzero_same : ∀ ψ ∈ nodeTestsC zero hist',
        MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0 :=
      fun ψ hψ => hsame ψ (List.mem_cons_of_mem _ (List.mem_append_left _ hψ))
    have hnonzero_same : ∀ ψ ∈ nodeTestsC nonzero hist',
        MvPolynomial.eval (Sum.elim x' y') ψ = 0 ↔ MvPolynomial.eval (Sum.elim x y) ψ = 0 :=
      fun ψ hψ => hsame ψ (List.mem_cons_of_mem _ (List.mem_append_right _ hψ))
    have hh1 : Fin.snoc (α := fun _ => ℂ) (fun k => MvPolynomial.eval (Sum.elim x y) (hist k))
        (MvPolynomial.eval (Sum.elim x y) mPoly) =
        (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) := (fin_snoc_eval _ hist mPoly).symm
    have hh2 : Fin.snoc (α := fun _ => ℂ) (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k))
        (MvPolynomial.eval (Sum.elim x' y') mPoly) =
        (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) := (fin_snoc_eval _ hist mPoly).symm
    have ht1 : MvPolynomial.eval (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k)) test =
        MvPolynomial.eval (Sum.elim x y) Φ := (eval_aeval_joint _ hist' test).symm
    have ht2 : MvPolynomial.eval (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k)) test =
        MvPolynomial.eval (Sum.elim x' y') Φ := (eval_aeval_joint _ hist' test).symm
    have hstep : ComplexTree.eval (.branch sender msg test zero nonzero) x' y'
        (fun k => MvPolynomial.eval (Sum.elim x' y') (hist k)) =
        (if MvPolynomial.eval (Sum.elim x' y') Φ = 0 then
          zero.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k))
         else nonzero.eval x' y' (fun k => MvPolynomial.eval (Sum.elim x' y') (hist' k))) := by
      cases sender with
      | alice =>
        rw [ComplexTree.eval]
        have hval : MvPolynomial.eval x' msg = MvPolynomial.eval (Sum.elim x' y') mPoly := by
          simp [mPoly, liftMsg, eval_liftLeft]
        rw [hval, hh2, ht2]
      | bob =>
        rw [ComplexTree.eval]
        have hval : MvPolynomial.eval y' msg = MvPolynomial.eval (Sum.elim x' y') mPoly := by
          simp [mPoly, liftMsg, eval_liftRight]
        rw [hval, hh2, ht2]
    have hstep0 : ComplexTree.eval (.branch sender msg test zero nonzero) x y
        (fun k => MvPolynomial.eval (Sum.elim x y) (hist k)) =
        (if MvPolynomial.eval (Sum.elim x y) Φ = 0 then
          zero.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k))
         else nonzero.eval x y (fun k => MvPolynomial.eval (Sum.elim x y) (hist' k))) := by
      cases sender with
      | alice =>
        rw [ComplexTree.eval]
        have hval : MvPolynomial.eval x msg = MvPolynomial.eval (Sum.elim x y) mPoly := by
          simp [mPoly, liftMsg, eval_liftLeft]
        rw [hval, hh1, ht1]
      | bob =>
        rw [ComplexTree.eval]
        have hval : MvPolynomial.eval y msg = MvPolynomial.eval (Sum.elim x y) mPoly := by
          simp [mPoly, liftMsg, eval_liftRight]
        rw [hval, hh1, ht1]
    rw [hstep, hstep0]
    by_cases h1 : MvPolynomial.eval (Sum.elim x y) Φ = 0
    · have h1' : MvPolynomial.eval (Sum.elim x' y') Φ = 0 := hΦsame.mpr h1
      simp only [h1, h1', ↓reduceIte]
      exact ih_zero hist' hzero_same
    · have h1' : MvPolynomial.eval (Sum.elim x' y') Φ ≠ 0 := fun h => h1 (hΦsame.mp h)
      simp only [h1, h1', ↓reduceIte]
      exact ih_nonzero hist' hnonzero_same

lemma zero_mem_rootSet (qs : List (Polynomial ℂ)) :
    (0 : ℂ) ∈ qs.foldr (fun q acc => q.roots.toFinset ∪ acc) ({0} : Finset ℂ) := by
  induction qs with
  | nil => simp
  | cons q tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    exact Or.inr ih

lemma mem_rootSet {qs : List (Polynomial ℂ)} {q : Polynomial ℂ} (hq : q ∈ qs) {t : ℂ}
    (ht : t ∈ q.roots.toFinset) :
    t ∈ qs.foldr (fun r acc => r.roots.toFinset ∪ acc) ({0} : Finset ℂ) := by
  induction qs with
  | nil => simp at hq
  | cons a tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hq with rfl | htl
    · exact Or.inl ht
    · exact Or.inr (ih htl)

lemma exists_nonzero_avoid_roots (qs : List (Polynomial ℂ)) (h0 : ∀ q ∈ qs, q ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ q ∈ qs, q.eval t ≠ 0 := by
  classical
  let bad : Finset ℂ := qs.foldr (fun q acc => q.roots.toFinset ∪ acc) {0}
  rcases Infinite.exists_notMem_finset bad with ⟨t, ht⟩
  refine ⟨t, fun h => ht (h ▸ zero_mem_rootSet qs), fun q hq hev => ?_⟩
  have hroot : t ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h0 q hq)]
    exact hev
  exact ht (mem_rootSet hq hroot)

/-- Main theorem (complex case): `2 * n` lower bound for every `n >= 2`. -/
theorem complex_ip_lower_bound_proof :
    ∀ (n : ℕ), 2 ≤ n → ∀ (P : ProbComplexProtocol n),
      P.Recognizes (ComplexIPZeroSet n) → 2 * n ≤ P.cost := by
  classical
  intro n hn P hrec
  by_contra hlt
  push Not at hlt
  let allTests : List (JointPoly ℂ n) :=
    (P.support.map fun e => nodeTestsC e.2 Fin.elim0).flatten
  have hall : ∀ Φ ∈ allTests, Φ = 0 ∨ ¬ (innerProdPoly ℂ n ∣ Φ) := by
    intro Φ hΦ
    rw [List.mem_flatten] at hΦ
    rcases hΦ with ⟨L, hL, hΦL⟩
    rw [List.mem_map] at hL
    rcases hL with ⟨e, he, rfl⟩
    have hcost : 0 + e.2.depth < 2 * n := by
      have := complexTree_depth_le_cost P e he
      omega
    exact nodeTestsC_not_dvd hn e.2 hcost Fin.elim0 Fin.elim0 (fun k => k.elim0) Φ hΦL
  let nzTests : List (JointPoly ℂ n) := allTests.filter fun Φ => decide (Φ ≠ 0)
  have hnz_ndvd : ∀ Φ ∈ nzTests, ¬ (innerProdPoly ℂ n ∣ Φ) := by
    intro Φ hΦ
    have hmem := List.mem_filter.mp hΦ
    exact (hall Φ hmem.1).resolve_left (of_decide_eq_true hmem.2)
  rcases exists_avoiding_zero_point (K := ℂ) hn nzTests hnz_ndvd with ⟨x, y, hip0, hx0, hnz_eval⟩
  let qs : List (Polynomial ℂ) := nzTests.map (slicePoly hn x y)
  have hqs_ne : ∀ q ∈ qs, q ≠ 0 := by
    intro q hq hq0
    rcases List.mem_map.mp hq with ⟨Φ, hΦ, rfl⟩
    have hev := congrArg (fun p => Polynomial.eval 0 p) hq0
    rw [eval_slicePoly, Polynomial.eval_zero] at hev
    have hupd : Function.update y (coord0 hn) (y (coord0 hn) + 0) = y := by
      simp [Function.update_eq_self]
    rw [hupd] at hev
    exact hnz_eval Φ hΦ hev
  rcases exists_nonzero_avoid_roots qs hqs_ne with ⟨t, ht0, ht_avoid⟩
  let y' : Fin n → ℂ := Function.update y (coord0 hn) (y (coord0 hn) + t)
  have hsame_all : ∀ Φ ∈ allTests,
      MvPolynomial.eval (Sum.elim x y') Φ = 0 ↔ MvPolynomial.eval (Sum.elim x y) Φ = 0 := by
    intro Φ hΦ
    by_cases h0 : Φ = 0
    · subst h0; simp
    · have hΦnz : Φ ∈ nzTests := List.mem_filter.mpr ⟨hΦ, decide_eq_true h0⟩
      have hqmem : slicePoly hn x y Φ ∈ qs := List.mem_map.mpr ⟨Φ, hΦnz, rfl⟩
      have hne1 : MvPolynomial.eval (Sum.elim x y') Φ ≠ 0 := by
        rw [← eval_slicePoly]
        exact ht_avoid _ hqmem
      have hne2 : MvPolynomial.eval (Sum.elim x y) Φ ≠ 0 := hnz_eval Φ hΦnz
      simp [hne1, hne2]
  have hprob : P.acceptProb x y' = P.acceptProb x y := by
    unfold ProbComplexProtocol.acceptProb
    congr 2
    refine List.filter_congr fun e he => ?_
    have hrun := complexTree_eval_eq_of_same_zero e.2 x y x y' Fin.elim0 fun Φ hΦ =>
      hsame_all Φ (List.mem_flatten.mpr ⟨nodeTestsC e.2 Fin.elim0,
        List.mem_map.mpr ⟨e, he, rfl⟩, hΦ⟩)
    have helim1 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y') (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    have helim2 : (fun k : Fin 0 => MvPolynomial.eval (Sum.elim x y) (Fin.elim0 k)) = Fin.elim0 :=
      funext fun k => k.elim0
    rw [helim1, helim2] at hrun
    exact hrun
  have hV_yes : ComplexIPZeroSet n x y := hip0
  have hV_no : ¬ ComplexIPZeroSet n x y' := by
    unfold ComplexIPZeroSet
    have hip' : ∑ i : Fin n, x i * y' i = x (coord0 hn) * t := by
      have hdiff : (∑ i : Fin n, x i * y' i) - (∑ i : Fin n, x i * y i) = x (coord0 hn) * t := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (coord0 hn)]
        · simp [y', Function.update_self]; ring
        · intro i _ hi; simp [y', Function.update_of_ne hi]
        · exact fun h => absurd (Finset.mem_univ _) h
      have hsub := eq_add_of_sub_eq hdiff
      rw [hip0, add_zero] at hsub
      exact hsub
    rw [hip']
    exact mul_ne_zero hx0 ht0
  have hge := (hrec x y).1 hV_yes
  have hle := (hrec x y').2 hV_no
  rw [hprob] at hle
  linarith

/-! ### Part 3: Sharpness at `n = 1` over `ℂ` and matching `2 * n` upper bounds -/

/-- Sharpness witness for `V(IP_1)` over `ℂ`: cost `1` with error `<= 1/3`. -/
theorem complex_ip_n1_cost_one_proof :
    ∃ (P : ProbComplexProtocol 1), P.Recognizes (ComplexIPZeroSet 1) ∧ P.cost = 1 := by
  let tA : ComplexTree 1 0 :=
    .branch .alice (MvPolynomial.X 0) (MvPolynomial.X 0) (.leaf true) (.leaf false)
  let tB : ComplexTree 1 0 :=
    .branch .bob (MvPolynomial.X 0) (MvPolynomial.X 0) (.leaf true) (.leaf false)
  let tC : ComplexTree 1 0 := .leaf true
  let P : ProbComplexProtocol 1 :=
    { support := [((1 : ℝ) / 3, tA), ((1 : ℝ) / 3, tB), ((1 : ℝ) / 3, tC)]
      pos_weights := by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> norm_num
      sum_weights := by norm_num }
  refine ⟨P, ?_, ?_⟩
  · intro x y
    have hsnoc0 : ∀ v : ℂ, Fin.snoc (α := fun _ => ℂ) Fin.elim0 v 0 = v := by
      intro v
      rw [← Fin.last_zero, Fin.snoc_last]
    have htA : tA.eval x y Fin.elim0 = decide (x 0 = 0) := by
      simp [tA, ComplexTree.eval, hsnoc0]
    have htB : tB.eval x y Fin.elim0 = decide (y 0 = 0) := by
      simp [tB, ComplexTree.eval, hsnoc0]
    have htC : tC.eval x y Fin.elim0 = true := rfl
    have hprob : P.acceptProb x y =
        (if x 0 = 0 then (1 : ℝ) / 3 else 0) +
        (if y 0 = 0 then (1 : ℝ) / 3 else 0) + (1 : ℝ) / 3 := by
      unfold ProbComplexProtocol.acceptProb
      simp only [P, List.filter_cons, List.filter_nil, htA, htB, htC]
      by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;> simp [hx, hy]
      ring
    have hV : ComplexIPZeroSet 1 x y ↔ x 0 = 0 ∨ y 0 = 0 := by
      simp [ComplexIPZeroSet, mul_eq_zero]
    constructor
    · intro h
      rw [hV] at h
      rw [hprob]
      rcases h with hx | hy
      · by_cases hy : y 0 = 0 <;> simp [hx, hy] <;> norm_num
      · by_cases hx : x 0 = 0 <;> simp [hx, hy] <;> norm_num
    · intro h
      rw [hV] at h
      push Not at h
      rw [hprob]
      simp [h.1, h.2]
  · simp [ProbComplexProtocol.cost, P, tA, tB, tC, ComplexTree.depth]

/-! #### Explicit deterministic `2 * n` upper bounds over `ℝ` and `ℂ` -/

noncomputable def finalTestPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin (2 * n)) K :=
  ∑ i : Fin n,
    MvPolynomial.X ⟨i.val, by omega⟩ * MvPolynomial.X ⟨n + i.val, by omega⟩

lemma eval_finalTestPoly {K : Type*} [CommSemiring K] {n : ℕ}
    (x y : Fin n → K) (h : Fin (2 * n) → K)
    (hx : ∀ i : Fin n, h ⟨i.val, by omega⟩ = x i)
    (hy : ∀ i : Fin n, h ⟨n + i.val, by omega⟩ = y i) :
    MvPolynomial.eval h (finalTestPoly K n) = ∑ i : Fin n, x i * y i := by
  unfold finalTestPoly
  rw [map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, hx i, hy i]

/-- Send remaining coordinates `r, r + 1, ..., 2 * n - 1` (Alice for `< n`, Bob for `>= n`),
    testing `∑ X_i Y_i` at the final internal node `r = 2 * n - 1`. -/
noncomputable def buildRealTreeAux (n : ℕ) :
    (rem : ℕ) → (r : ℕ) → (hsum : r + rem = 2 * n) → RealTree n r
  | 0, _, _ => .leaf true
  | 1, r, hsum =>
    let msg : MvPolynomial (Fin n) ℝ := MvPolynomial.X ⟨r - n, by omega⟩
    let test : MvPolynomial (Fin (r + 1)) ℝ :=
      MvPolynomial.rename (finCongr hsum.symm) (finalTestPoly ℝ n)
    .branch .bob msg test (.leaf true) (.leaf true) (.leaf false)
  | rem + 2, r, hsum =>
    let sender : Party := if r < n then .alice else .bob
    let msg : MvPolynomial (Fin n) ℝ :=
      if hlt : r < n then MvPolynomial.X ⟨r, hlt⟩ else MvPolynomial.X ⟨r - n, by omega⟩
    let child := buildRealTreeAux n (rem + 1) (r + 1) (by omega)
    .branch sender msg 0 child child child

lemma buildRealTreeAux_depth (n rem r : ℕ) (hsum : r + rem = 2 * n) :
    (buildRealTreeAux n rem r hsum).depth = rem := by
  induction rem generalizing r with
  | zero => rfl
  | succ rem ih =>
    cases rem with
    | zero =>
      simp [buildRealTreeAux, RealTree.depth]
    | succ rem' =>
      simp only [buildRealTreeAux, RealTree.depth, ih (r + 1) (by omega), max_self]
      omega

lemma buildRealTreeAux_eval (n : ℕ) (hn : 1 ≤ n) (rem r : ℕ) (hsum : r + rem = 2 * n)
    (hrem : 1 ≤ rem) (x y : Fin n → ℝ) (h : Fin r → ℝ)
    (hpref : ∀ k : Fin r, h k = if hlt : k.val < n then x ⟨k.val, hlt⟩ else y ⟨k.val - n, by omega⟩) :
    (buildRealTreeAux n rem r hsum).eval x y h = decide ((∑ i : Fin n, x i * y i) ≤ 0) := by
  induction rem generalizing r with
  | zero => omega
  | succ rem ih =>
    cases rem with
    | zero =>
      have hr : r = 2 * n - 1 := by omega
      dsimp only [buildRealTreeAux, RealTree.eval]
      set h' : Fin (r + 1) → ℝ := Fin.snoc h (MvPolynomial.eval y (MvPolynomial.X ⟨r - n, by omega⟩))
      have hh' : ∀ k : Fin (r + 1),
          h' k = if hlt : k.val < n then x ⟨k.val, hlt⟩ else y ⟨k.val - n, by omega⟩ := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simp only [h', Fin.snoc_last, MvPolynomial.eval_X, Fin.val_last]
          have hnot : ¬ (r < n) := by omega
          simp [hnot]
        · intro j
          simp only [h', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hpref j
      have htest : MvPolynomial.eval h'
          (MvPolynomial.rename (finCongr hsum.symm) (finalTestPoly ℝ n)) =
          ∑ i : Fin n, x i * y i := by
        rw [MvPolynomial.eval_rename]
        apply eval_finalTestPoly x y (h' ∘ finCongr hsum.symm)
        · intro i
          have hk := hh' (finCongr hsum.symm ⟨i.val, by omega⟩)
          simpa [Function.comp_def, i.isLt] using hk
        · intro i
          have hk := hh' (finCongr hsum.symm ⟨n + i.val, by omega⟩)
          have hnot : ¬ (n + i.val < n) := by omega
          have hsub : n + i.val - n = i.val := by omega
          simpa [Function.comp_def, hnot, hsub] using hk
      rw [htest]
      by_cases hlt : (∑ i : Fin n, x i * y i) < 0
      · have hle : (∑ i : Fin n, x i * y i) ≤ 0 := le_of_lt hlt
        simp [hlt, hle]
      · by_cases heq : (∑ i : Fin n, x i * y i) = 0
        · simp [heq]
        · have hnotle : ¬ ((∑ i : Fin n, x i * y i) ≤ 0) := by
            intro hle
            rcases lt_or_eq_of_le hle with h1 | h2
            · exact hlt h1
            · exact heq h2
          simp [hlt, heq, hnotle]
    | succ rem' =>
      dsimp only [buildRealTreeAux, RealTree.eval]
      simp only [map_zero, lt_irrefl, ↓reduceIte]
      apply ih (r + 1) (by omega) (by omega)
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last, Fin.val_last]
        by_cases hlt : r < n
        · simp [hlt]
        · simp [hlt]
      · intro j
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hpref j

/-- Matching upper bound over `ℝ`: deterministic valid protocol of cost `2 * n`. -/
theorem real_ip_upper_bound_proof :
    ∀ (n : ℕ), ∃ (P : ProbRealProtocol n), P.Recognizes (RealIPSet n) ∧ P.cost = 2 * n := by
  classical
  intro n
  let T : RealTree n 0 := buildRealTreeAux n (2 * n) 0 (by omega)
  let P : ProbRealProtocol n :=
    { support := [(1, T)]
      pos_weights := by intro e he; simp at he; rw [he]; norm_num
      sum_weights := by simp }
  refine ⟨P, ?_, ?_⟩
  · intro x y
    have heval : T.eval x y Fin.elim0 = decide (RealIPSet n x y) := by
      cases n with
      | zero =>
        simp [T, buildRealTreeAux, RealTree.eval, RealIPSet]
      | succ m =>
        exact buildRealTreeAux_eval (m + 1) (by omega) (2 * (m + 1)) 0 (by omega) (by omega)
          x y Fin.elim0 (fun k => k.elim0)
    have hprob : P.acceptProb x y = if RealIPSet n x y then 1 else 0 := by
      unfold ProbRealProtocol.acceptProb
      simp only [P, List.filter_cons, List.filter_nil, heval]
      by_cases h : RealIPSet n x y <;> simp [h]
    constructor
    · intro h; simp only [hprob, h, ↓reduceIte]; norm_num
    · intro h; simp only [hprob, h, ↓reduceIte]; norm_num
  · simp [ProbRealProtocol.cost, P, T, buildRealTreeAux_depth]

noncomputable def buildComplexTreeAux (n : ℕ) :
    (rem : ℕ) → (r : ℕ) → (hsum : r + rem = 2 * n) → ComplexTree n r
  | 0, _, _ => .leaf true
  | 1, r, hsum =>
    let msg : MvPolynomial (Fin n) ℂ := MvPolynomial.X ⟨r - n, by omega⟩
    let test : MvPolynomial (Fin (r + 1)) ℂ :=
      MvPolynomial.rename (finCongr hsum.symm) (finalTestPoly ℂ n)
    .branch .bob msg test (.leaf true) (.leaf false)
  | rem + 2, r, hsum =>
    let sender : Party := if r < n then .alice else .bob
    let msg : MvPolynomial (Fin n) ℂ :=
      if hlt : r < n then MvPolynomial.X ⟨r, hlt⟩ else MvPolynomial.X ⟨r - n, by omega⟩
    let child := buildComplexTreeAux n (rem + 1) (r + 1) (by omega)
    .branch sender msg 0 child child

lemma buildComplexTreeAux_depth (n rem r : ℕ) (hsum : r + rem = 2 * n) :
    (buildComplexTreeAux n rem r hsum).depth = rem := by
  induction rem generalizing r with
  | zero => rfl
  | succ rem ih =>
    cases rem with
    | zero =>
      simp [buildComplexTreeAux, ComplexTree.depth]
    | succ rem' =>
      simp only [buildComplexTreeAux, ComplexTree.depth, ih (r + 1) (by omega), max_self]
      omega

lemma buildComplexTreeAux_eval (n : ℕ) (hn : 1 ≤ n) (rem r : ℕ) (hsum : r + rem = 2 * n)
    (hrem : 1 ≤ rem) (x y : Fin n → ℂ) (h : Fin r → ℂ)
    (hpref : ∀ k : Fin r, h k = if hlt : k.val < n then x ⟨k.val, hlt⟩ else y ⟨k.val - n, by omega⟩) :
    (buildComplexTreeAux n rem r hsum).eval x y h = decide ((∑ i : Fin n, x i * y i) = 0) := by
  classical
  induction rem generalizing r with
  | zero => omega
  | succ rem ih =>
    cases rem with
    | zero =>
      have hr : r = 2 * n - 1 := by omega
      dsimp only [buildComplexTreeAux, ComplexTree.eval]
      set h' : Fin (r + 1) → ℂ := Fin.snoc h (MvPolynomial.eval y (MvPolynomial.X ⟨r - n, by omega⟩))
      have hh' : ∀ k : Fin (r + 1),
          h' k = if hlt : k.val < n then x ⟨k.val, hlt⟩ else y ⟨k.val - n, by omega⟩ := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simp only [h', Fin.snoc_last, MvPolynomial.eval_X, Fin.val_last]
          have hnot : ¬ (r < n) := by omega
          simp [hnot]
        · intro j
          simp only [h', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hpref j
      have htest : MvPolynomial.eval h'
          (MvPolynomial.rename (finCongr hsum.symm) (finalTestPoly ℂ n)) =
          ∑ i : Fin n, x i * y i := by
        rw [MvPolynomial.eval_rename]
        apply eval_finalTestPoly x y (h' ∘ finCongr hsum.symm)
        · intro i
          have hk := hh' (finCongr hsum.symm ⟨i.val, by omega⟩)
          simpa [Function.comp_def, i.isLt] using hk
        · intro i
          have hk := hh' (finCongr hsum.symm ⟨n + i.val, by omega⟩)
          have hnot : ¬ (n + i.val < n) := by omega
          have hsub : n + i.val - n = i.val := by omega
          simpa [Function.comp_def, hnot, hsub] using hk
      rw [htest]
      by_cases heq : (∑ i : Fin n, x i * y i) = 0 <;> simp [heq]
    | succ rem' =>
      dsimp only [buildComplexTreeAux, ComplexTree.eval]
      simp only [map_zero, ↓reduceIte]
      apply ih (r + 1) (by omega) (by omega)
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last, Fin.val_last]
        by_cases hlt : r < n
        · simp [hlt]
        · simp [hlt]
      · intro j
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hpref j

/-- Matching upper bound over `ℂ`: deterministic valid protocol of cost `2 * n`. -/
theorem complex_ip_upper_bound_proof :
    ∀ (n : ℕ), ∃ (P : ProbComplexProtocol n), P.Recognizes (ComplexIPZeroSet n) ∧ P.cost = 2 * n := by
  classical
  intro n
  let T : ComplexTree n 0 := buildComplexTreeAux n (2 * n) 0 (by omega)
  let P : ProbComplexProtocol n :=
    { support := [(1, T)]
      pos_weights := by intro e he; simp at he; rw [he]; norm_num
      sum_weights := by simp }
  refine ⟨P, ?_, ?_⟩
  · intro x y
    have heval : T.eval x y Fin.elim0 = decide (ComplexIPZeroSet n x y) := by
      cases n with
      | zero =>
        simp [T, buildComplexTreeAux, ComplexTree.eval, ComplexIPZeroSet]
      | succ m =>
        exact buildComplexTreeAux_eval (m + 1) (by omega) (2 * (m + 1)) 0 (by omega) (by omega)
          x y Fin.elim0 (fun k => k.elim0)
    have hprob : P.acceptProb x y = if ComplexIPZeroSet n x y then 1 else 0 := by
      unfold ProbComplexProtocol.acceptProb
      simp only [P, List.filter_cons, List.filter_nil, heval]
      by_cases h : ComplexIPZeroSet n x y <;> simp [h]
    constructor
    · intro h; simp only [hprob, h, ↓reduceIte]; norm_num
    · intro h; simp only [hprob, h, ↓reduceIte]; norm_num
  · simp [ProbComplexProtocol.cost, P, T, buildComplexTreeAux_depth]

end AlgCommIP
