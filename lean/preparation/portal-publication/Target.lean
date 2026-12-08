import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

open Equiv Equiv.Perm

/-- The representative of a cycle is its largest label. -/
def l4hMaoRow10IsCycleMax {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Perm (Fin n)) (x : Fin n) :
    Decidable (l4hMaoRow10IsCycleMax p x) := by
  unfold l4hMaoRow10IsCycleMax
  infer_instance

/-- Include singleton cycles and follow the permutation from the chosen representative. -/
def l4hMaoRow10CycleWord {n : ℕ} (p : Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  if p x = x then [x] else p.toList x

/-- The Foata word lists cycles in increasing order of their largest labels. -/
def l4hMaoRow10FoataWord {n : ℕ} (p : Perm (Fin n)) : List (Fin n) :=
  ((Finset.univ.filter (l4hMaoRow10IsCycleMax p)).sort (· ≤ ·)).flatMap
    (l4hMaoRow10CycleWord p)

/-- Counts positions i with i < p(i). -/
def l4hMaoRow10Exc {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => i < p i)).card

/-- Counts positions i with i ≤ p(i), including fixed points. -/
def l4hMaoRow10Wexc {n : ℕ} (p : Perm (Fin n)) : ℤ :=
  (Finset.univ.filter (fun i => i ≤ p i)).card

/-- The word equation specifies u = F⁻¹(Q²(F(p))). One Foatic step gives u.symm. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p u : Perm (Fin n)),
    l4hMaoRow10FoataWord u = (l4hMaoRow10FoataWord p).reverse.map Fin.rev →
    l4hMaoRow10Wexc p + l4hMaoRow10Exc p =
      l4hMaoRow10Exc p - l4hMaoRow10Exc u.symm + (n : ℤ)
