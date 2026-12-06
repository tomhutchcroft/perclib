/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/Moments/DenjoyCarleman.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Carleman classes and weight sequences

## Main declarations

* `ProbabilityTheory.CarlemanClass` specifies uniform bounds on all derivatives.
* `ProbabilityTheory.IsQuasianalyticCarleman` specifies uniqueness from the jet at zero.
* `ProbabilityTheory.SatisfiesCarlemanSeries` is the reciprocal-root divergence test.
* `ProbabilityTheory.IsLogConvexSeq` uses the consecutive three-term inequality.
-/

@[expose] public section

namespace ProbabilityTheory

/-- The Carleman class $\mathcal{C}\{M_n\}$ of smooth functions $f : \mathbb{R} \to \mathbb{R}$
admitting constants $\beta, B > 0$ with $|f^{(n)}(x)| \le \beta B^n M_n$ for all $n, x$. -/
def CarlemanClass (M : ℕ → ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n}

/-- Definitional unfolding of `ProbabilityTheory.CarlemanClass`. -/
lemma carlemanClass_def (M : ℕ → ℝ) :
    CarlemanClass M = {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n} :=
  rfl

@[simp, grind =]
lemma mem_carlemanClass_iff {M : ℕ → ℝ} {f : ℝ → ℝ} :
    f ∈ CarlemanClass M ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ β B : ℝ, 0 < β ∧ 0 < B ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ β * B ^ n * M n :=
  Iff.rfl

/-- Single-constant characterization of `CarlemanClass M`: $\beta B^n M_n \iff C^{n+1} M_n$. -/
theorem mem_carlemanClass_iff_exists_pow {M : ℕ → ℝ} {f : ℝ → ℝ} :
    f ∈ CarlemanClass M ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n f x| ≤ C ^ (n + 1) * M n := by
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, max β B, lt_max_of_lt_left hβ, fun n x ↦ ?_⟩,
    fun ⟨hf, C, hC, hb⟩ ↦ ⟨hf, C, C, hC, hC, fun n x ↦ by simpa [pow_succ'] using hb n x⟩⟩
  have hMn : 0 ≤ M n :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hb n 0)) (mul_pos hβ (pow_pos hB n))
  refine (hb n x).trans ?_; rw [pow_succ']; gcongr
  · exact le_max_left β B
  · exact le_max_right β B

lemma zero_mem_carlemanClass {M : ℕ → ℝ} (hM : ∀ n : ℕ, 0 ≤ M n) :
    (0 : ℝ → ℝ) ∈ CarlemanClass M :=
  ⟨contDiff_const, 1, 1, one_pos, one_pos, fun n _ ↦ by simp [iteratedDeriv_const_zero, hM n]⟩

lemma carlemanClass_mono {M N : ℕ → ℝ} (hMN : ∀ n : ℕ, M n ≤ N n) :
    CarlemanClass M ⊆ CarlemanClass N := fun _ ⟨hf, β, B, hβ, hB, hb⟩ ↦
  ⟨hf, β, B, hβ, hB, fun n x ↦ (hb n x).trans
    (mul_le_mul_of_nonneg_left (hMN n) (mul_pos hβ (pow_pos hB n)).le)⟩

lemma carlemanClass_smul {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    CarlemanClass (fun n ↦ c * M n) = CarlemanClass M := by
  ext f; simp only [mem_carlemanClass_iff]
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β * c, B, mul_pos hβ hc, hB, fun n x ↦ by
      linarith [hb n x, show β * B ^ n * (c * M n) = β * c * B ^ n * M n by ring]⟩,
    fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β / c, B, div_pos hβ hc, hB, fun n x ↦ by
      have : β / c * B ^ n * (c * M n) = β * B ^ n * M n := by field_simp
      linarith [hb n x]⟩⟩

lemma carlemanClass_mul_pow {M : ℕ → ℝ} {r : ℝ} (hr : 0 < r) :
    CarlemanClass (fun n ↦ r ^ n * M n) = CarlemanClass M := by
  ext f; simp only [mem_carlemanClass_iff]
  refine ⟨fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β, B * r, hβ, mul_pos hB hr, fun n x ↦ by
      have : β * (B * r) ^ n * M n = β * B ^ n * (r ^ n * M n) := by rw [mul_pow]; ring
      linarith [hb n x]⟩,
    fun ⟨hf, β, B, hβ, hB, hb⟩ ↦ ⟨hf, β, B / r, hβ, div_pos hB hr, fun n x ↦ by
      have : β * (B / r) ^ n * (r ^ n * M n) = β * B ^ n * M n := by rw [div_pow]; field_simp
      linarith [hb n x]⟩⟩

lemma comp_add_mem_carlemanClass {M : ℕ → ℝ} {f : ℝ → ℝ} (hf : f ∈ CarlemanClass M) (x₀ : ℝ) :
    (fun x ↦ f (x + x₀)) ∈ CarlemanClass M := by
  rcases hf with ⟨hdiff, β, B, hβ, hB, hb⟩
  exact ⟨hdiff.comp (contDiff_id.add contDiff_const), β, B, hβ, hB, fun n x ↦ by
    rw [iteratedDeriv_comp_add_const]; exact hb n (x + x₀)⟩

lemma comp_mul_mem_carlemanClass {M : ℕ → ℝ} {f : ℝ → ℝ} (hf : f ∈ CarlemanClass M) (c : ℝ) :
    (fun x ↦ f (c * x)) ∈ CarlemanClass M := by
  rcases hf with ⟨hdiff, β, B, hβ, hB, hb⟩
  refine ⟨hdiff.comp (contDiff_const.mul contDiff_id), β, B * max |c| 1, hβ,
    mul_pos hB (lt_max_of_lt_right one_pos), fun n x ↦ ?_⟩
  rw [iteratedDeriv_comp_const_mul (hdiff.of_le (WithTop.coe_le_coe.mpr le_top)), abs_mul, abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) (le_max_left |c| 1) n) (hb n (c * x))
    (abs_nonneg _) (pow_nonneg (le_trans (abs_nonneg c) (le_max_left _ _)) n)).trans_eq
    (by rw [mul_pow]; ring)

/-- A class $\mathcal{C}$ of functions $\mathbb{R} \to \mathbb{R}$ is *quasi-analytic* in the
sense of Carleman if $f \in \mathcal{C}$ with $f^{(n)}(0) = 0$ for all $n$ implies $f = 0$. -/
def IsQuasianalyticCarleman (𝒞 : Set (ℝ → ℝ)) : Prop :=
  ∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0

/-- Definitional unfolding of `ProbabilityTheory.IsQuasianalyticCarleman`. -/
lemma isQuasianalyticCarleman_def (𝒞 : Set (ℝ → ℝ)) :
    IsQuasianalyticCarleman 𝒞 = (∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0) := rfl

@[simp, grind =]
lemma isQuasianalyticCarleman_iff {𝒞 : Set (ℝ → ℝ)} :
    IsQuasianalyticCarleman 𝒞 ↔ ∀ f ∈ 𝒞, (∀ n : ℕ, iteratedDeriv n f 0 = 0) → f = 0 := Iff.rfl

lemma IsQuasianalyticCarleman.anti {𝒞₁ 𝒞₂ : Set (ℝ → ℝ)} (hsub : 𝒞₁ ⊆ 𝒞₂)
    (h₂ : IsQuasianalyticCarleman 𝒞₂) : IsQuasianalyticCarleman 𝒞₁ :=
  fun f hf h0 ↦ h₂ f (hsub hf) h0

/-- Translation invariance of `CarlemanClass M` implies that vanishing of all derivatives at $0$
characterizes quasi-analyticity at every base point $x_0 \in \mathbb{R}$. -/
theorem isQuasianalyticCarleman_carlemanClass_iff_forall_point {M : ℕ → ℝ} :
    IsQuasianalyticCarleman (CarlemanClass M) ↔
      ∀ f ∈ CarlemanClass M, ∀ x₀ : ℝ, (∀ n : ℕ, iteratedDeriv n f x₀ = 0) → f = 0 := by
  refine ⟨fun hqa f hf x₀ h0 ↦ ?_, fun h f hf h0 ↦ h f hf 0 h0⟩
  have hshift := hqa (fun x ↦ f (x + x₀)) (comp_add_mem_carlemanClass hf x₀) fun n ↦ by
    rw [iteratedDeriv_comp_add_const]; simpa using h0 n
  ext x; simpa using congr_fun hshift (x - x₀)

/-- Carleman's divergence condition for $M : \mathbb{N} \to \mathbb{R}$: either some $M_{n+1} \le 0$
or $\sum_{n=0}^\infty M_{n+1}^{-1/(n+1)}$ diverges, guarding against totalized `0 ^ (-1/(n+1))`. -/
def SatisfiesCarlemanSeries (M : ℕ → ℝ) : Prop :=
  (∃ n : ℕ, M (n + 1) ≤ 0) ∨ ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)))

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesCarlemanSeries`. -/
lemma satisfiesCarlemanSeries_def (M : ℕ → ℝ) :
    SatisfiesCarlemanSeries M = ((∃ n : ℕ, M (n + 1) ≤ 0) ∨
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)))) := rfl

@[simp, grind =]
lemma satisfiesCarlemanSeries_iff {M : ℕ → ℝ} :
    SatisfiesCarlemanSeries M ↔ (∃ n : ℕ, M (n + 1) ≤ 0) ∨
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) := Iff.rfl

lemma satisfiesCarlemanSeries_of_exists_nonpos {M : ℕ → ℝ} (h : ∃ n : ℕ, M (n + 1) ≤ 0) :
    SatisfiesCarlemanSeries M := Or.inl h

lemma satisfiesCarlemanSeries_iff_not_summable {M : ℕ → ℝ} (hM : ∀ n : ℕ, 0 < M (n + 1)) :
    SatisfiesCarlemanSeries M ↔
      ¬ Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) := by
  simp only [satisfiesCarlemanSeries_iff, or_iff_right_iff_imp]
  rintro ⟨n, hn⟩; exact absurd (hM n) (not_lt_of_ge hn)

/-- A nonnegative sequence $M : \mathbb{N} \to \mathbb{R}$ is *log-convex* if
$M_{n+1}^2 \le M_n M_{n+2}$ for all $n \in \mathbb{N}$. -/
def IsLogConvexSeq (M : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)

/-- Definitional unfolding of `ProbabilityTheory.IsLogConvexSeq`. -/
lemma isLogConvexSeq_def (M : ℕ → ℝ) :
    IsLogConvexSeq M = ((∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)) := rfl

@[simp, grind =]
lemma isLogConvexSeq_iff {M : ℕ → ℝ} :
    IsLogConvexSeq M ↔ (∀ n : ℕ, 0 ≤ M n) ∧ ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2) := Iff.rfl

lemma IsLogConvexSeq.pos_of_forall_succ_pos {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M (n + 1)) : ∀ n : ℕ, 0 < M n
  | 0 => by
    by_contra h0; have hsq := hlog.2 0; rw [le_antisymm (not_lt.mp h0) (hlog.1 0), zero_mul] at hsq
    exact (hpos 0).ne' (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  | n + 1 => hpos n

lemma IsLogConvexSeq.antitone_ratio {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) : Antitone (fun n : ℕ ↦ M n / M (n + 1)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [div_le_div_iff₀ (hpos (n + 2)) (hpos (n + 1))]; simpa [sq, mul_comm] using hlog.2 n

end ProbabilityTheory
