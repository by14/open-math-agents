import Mathlib

/-!
# The zero-base Magnus series in MathOverflow 395085

Source: https://mathoverflow.net/questions/395085 (genus_3_amoeba).
Formalization: by14. The MSE crosspost, answer 4169874, describes a symmetry of the
even-degree integrands. The coefficient below is the descent coefficient in the question.

The integration path from zero to a complex argument is the straight segment. A regular
ray avoids the other pole at 1. A real or imaginary component has its usual improper
integral when the truncated integrals converge to a finite value. Inner integration is
performed before outer integration, and each degree is evaluated before summing the series.
The question asks for a closed form. Under its stated zero lower limits the ordinary
series has no value at any such nonzero argument. No regularization is specified.
-/

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OMA.S_mo_395085

noncomputable section

abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ

def kernel (v : ℂ) : CMat :=
  !![0, 1 / v; 1 / (2 * (v - 1) ^ 2), 0]

/-- Pullback of the matrix differential along the segment parametrized by t ↦ z t. -/
def rayKernel (z : ℂ) (t : ℝ) : CMat := z • kernel (z * (t : ℂ))

def RegularRay (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, z * (t : ℂ) ≠ 1

def HasImproper (b : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  (∀ e, 0 < e → e < b → IntervalIntegrable f volume e b) ∧
    Tendsto (fun e => ∫ t in e..b, f t) (𝓝[>] 0) (𝓝 v)

/-- Time variables are supplied from the outermost integral to the innermost. -/
def HasIterated : ℕ → ℝ → (List ℝ → ℝ) → ℝ → Prop
  | 0, _, f, v => v = f []
  | 1, b, f, v => HasImproper b (fun t => f [t]) v
  | n + 2, b, f, v =>
    ∃ g : ℝ → ℝ, (∀ t, 0 < t → t < b →
      HasIterated (n + 1) t (fun ts => f (t :: ts)) (g t)) ∧ HasImproper b g v

/-- Matrix factors keep the order specified by the permutation. -/
def integrand {d : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin d)) (ts : List ℝ) : CMat :=
  (List.ofFn (fun j : Fin d => rayKernel z (ts.getD (σ j).val 0))).prod

def descents {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => σ j.succ < σ j.castSucc)).card

def weight {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  (-Complex.I / (Real.sqrt 2 : ℂ)) ^ (n + 1) * (-1 : ℂ) ^ descents σ /
    (((n + 1 : ℕ) : ℂ) * ((n.choose (descents σ) : ℕ) : ℂ))

def HasOrdinaryMagnusSum (z : ℂ) (Ω : CMat) : Prop :=
  ∃ M : (n : ℕ) → Equiv.Perm (Fin (n + 1)) → CMat,
    (∀ n σ i j,
      HasIterated (n + 1) 1 (fun ts => (integrand z σ ts i j).re) (M n σ i j).re ∧
      HasIterated (n + 1) 1 (fun ts => (integrand z σ ts i j).im) (M n σ i j).im) ∧
    HasSum (fun n i j => ∑ σ : Equiv.Perm (Fin (n + 1)), weight σ * M n σ i j) Ω

theorem main : ∀ z : ℂ, RegularRay z → ¬ ∃ Ω : CMat, HasOrdinaryMagnusSum z Ω := by
  sorry

end

end OMA.S_mo_395085
