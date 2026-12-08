-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

open Equiv Equiv.Perm
open D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

private theorem maoFoataWord_eq_canonicalWord {n : ℕ} (p : Perm (Fin n)) :
    l4hMaoRow10FoataWord p = canonicalWord p := by
  have h :
      ((Finset.univ.filter (l4hMaoRow10IsCycleMax p)).sort (· ≤ ·)) = cycleMaxima p := by
    unfold cycleMaxima
    congr 1
    ext x
    simp [l4hMaoRow10IsCycleMax, IsCycleMax]
  unfold l4hMaoRow10FoataWord canonicalWord
  rw [h]
  rfl

private def maoDrop {n : ℕ} (a b : Fin n) : ℕ :=
  if b < a then 1 else 0

private def maoDescFrom {n : ℕ} (a : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | b :: tail => maoDrop a b + maoDescFrom b tail

private def maoDesc {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: tail => maoDescFrom a tail

private theorem maoDescFrom_append {n : ℕ} (a : Fin n) (l r : List (Fin n)) :
    maoDescFrom a (l ++ r) = maoDescFrom a l + maoDescFrom (l.getLastD a) r := by
  induction l generalizing a with
  | nil => simp [maoDescFrom]
  | cons b tail ih =>
    rw [List.cons_append, maoDescFrom, ih, maoDescFrom, Nat.add_assoc]
    cases tail with
    | nil => simp
    | cons c tail =>
      have hne : c :: tail ≠ [] := List.cons_ne_nil _ _
      simp [List.getLast?_eq_some_getLast hne]

private theorem maoDesc_append_cons {n : ℕ} (a b : Fin n) (l r : List (Fin n)) :
    maoDesc ((a :: l) ++ (b :: r)) =
      maoDesc (a :: l) + maoDrop (l.getLastD a) b + maoDesc (b :: r) := by
  simp only [List.cons_append, maoDesc, maoDescFrom_append, maoDescFrom, Nat.add_assoc]

private theorem maoDesc_reverse_complement {n : ℕ} (l : List (Fin n)) :
    maoDesc (l.reverse.map Fin.rev) = maoDesc l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases l with _ | ⟨b, tail⟩
    · rfl
    rw [List.reverse_cons, List.map_append]
    have h : ∃ x xs, (b :: tail).reverse.map Fin.rev = x :: xs := by
      cases hw : (b :: tail).reverse.map Fin.rev with
      | nil => simp at hw
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨x, xs, hw⟩ := h
    have hlast : xs.getLastD x = b.rev := by
      have hlast' : ((b :: tail).reverse.map Fin.rev).getLast? = some b.rev := by simp
      rw [hw] at hlast'
      simpa [List.getLastD_eq_getLast?, List.getLast?_cons] using hlast'
    rw [hw, List.map_singleton, maoDesc_append_cons, ← hw, ih, hlast]
    simp [maoDesc, maoDescFrom, maoDrop, Fin.rev_lt_rev, Nat.add_comm]

private theorem maoCycle_closed_chain {n : ℕ} (p : Perm (Fin n)) (x : Fin n) :
    (cycleWord p x ++ [x]).IsChain (fun a b => p a = b) := by
  by_cases hx : p x = x
  · simp [cycleWord, hx]
  have hmem : x ∈ p.support := mem_support.mpr hx
  have hne : p.toList x ≠ [] := fun h => (toList_eq_nil_iff.mp h) hmem
  have hlast : p ((p.toList x).getLast hne) = x := by
    rw [← p.next_toList_eq_apply x _ (List.getLast_mem hne),
      List.next_getLast_eq_head _ hne (p.nodup_toList x), List.head_eq_getElem,
      p.toList_getElem_zero x hmem]
  have hchain : (p.toList x).IsChain (fun a b => p a = b) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [p.getElem_toList, p.getElem_toList, pow_succ', mul_apply]
  simp only [cycleWord, ite_eq_right hx, List.isChain_append, List.isChain_singleton,
    List.head?_singleton, List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
    true_and]
  exact ⟨hchain, fun a ha b hb => by rw [← ha, ← hb, hlast]⟩

private theorem maoDesc_of_chain {n : ℕ} (p : Perm (Fin n)) (l : List (Fin n))
    (x : Fin n) (h : (l ++ [x]).IsChain (fun a b => p a = b)) :
    maoDesc (l ++ [x]) = l.countP (fun a => p a < a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil =>
      simp [List.isChain_cons_cons] at h
      simp [maoDesc, maoDescFrom, maoDrop, h, List.countP_cons]
    | cons b tail =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
      have ht := ih htail
      simp only [List.cons_append, maoDesc, maoDescFrom] at ht ⊢
      simp [ht, maoDrop, hab, List.countP_cons, Nat.add_comm]

private theorem maoDesc_cycle {n : ℕ} (p : Perm (Fin n)) (x : Fin n) (hx : IsCycleMax p x) :
    maoDesc (cycleWord p x) = (cycleWord p x).countP (fun a => p a < a) := by
  obtain ⟨tail, hword⟩ := cycleWord_cons p x
  have hlast : tail.getLastD x ≤ x := hx _ (mem_cycleWord.mp (by
    rw [hword]
    exact List.getLastD_mem_cons))
  have hc := maoDesc_of_chain p (cycleWord p x) x (maoCycle_closed_chain p x)
  rw [hword, maoDesc_append_cons,
    show maoDrop (tail.getLastD x) x = 0 from ite_eq_right (not_lt_of_ge hlast),
    show maoDesc [x] = 0 from rfl] at hc
  rw [hword]
  simpa only [Nat.add_zero] using hc

private theorem maoDesc_flatMap_cycles {n : ℕ} (p : Perm (Fin n)) (maxima : List (Fin n))
    (hmax : ∀ x ∈ maxima, IsCycleMax p x) (hs : maxima.Pairwise (· < ·)) :
    maoDesc (maxima.flatMap (cycleWord p)) =
      (maxima.flatMap (cycleWord p)).countP (fun a => p a < a) := by
  induction maxima with
  | nil => rfl
  | cons x maxima ih =>
    have hx := hmax x (by simp)
    have hrest := ih (fun y hy => hmax y (List.mem_cons_of_mem _ hy)) (List.pairwise_cons.mp hs).2
    rw [List.flatMap_cons, List.countP_append]
    rcases maxima with _ | ⟨y, ys⟩
    · simpa using maoDesc_cycle p x hx
    obtain ⟨tail, hword⟩ := cycleWord_cons p x
    obtain ⟨rest, hrestWord⟩ := cycleWord_cons p y
    have hlast : tail.getLastD x ≤ x := hx _ (mem_cycleWord.mp (by
      rw [hword]
      exact List.getLastD_mem_cons))
    have hxy := (List.pairwise_cons.mp hs).1 y (by simp)
    have hcat : (y :: ys).flatMap (cycleWord p) = y :: (rest ++ ys.flatMap (cycleWord p)) := by
      simp [hrestWord]
    conv_lhs => rw [hword, hcat, maoDesc_append_cons, ← hword, ← hcat]
    rw [show maoDrop (tail.getLastD x) y = 0 from ite_eq_right (not_lt_of_ge (hlast.trans hxy.le)),
      Nat.add_zero, maoDesc_cycle p x hx, hrest]

private theorem maoDesc_canonical_word {n : ℕ} (p : Perm (Fin n)) :
    maoDesc (canonicalWord p) = ((Finset.univ.filter (fun a => p a < a)).card) := by
  have h := maoDesc_flatMap_cycles p (cycleMaxima p)
    (fun _ hx => mem_cycleMaxima.mp hx) (cycleMaxima_sorted p)
  change maoDesc (canonicalWord p) = (canonicalWord p).countP _ at h
  rw [h, ← (canonicalWord_nodup p).card_eq_countP]
  congr 1
  ext x
  simp [mem_canonicalWord]

private theorem maoExc_inverse {n : ℕ} (p : Perm (Fin n)) :
    l4hMaoRow10Exc p.symm = (Finset.univ.filter (fun a => p a < a)).card := by
  unfold l4hMaoRow10Exc
  congr 1
  refine Finset.card_bij' (fun a _ => p.symm a) (fun a _ => p a) ?_ ?_ ?_ ?_
  all_goals simp

private theorem maoWexc_add_antiexc {n : ℕ} (p : Perm (Fin n)) :
    l4hMaoRow10Wexc p + ((Finset.univ.filter (fun a => p a < a)).card : ℤ) = n := by
  unfold l4hMaoRow10Wexc
  exact_mod_cast (by
    simpa [not_le] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun a => a ≤ p a))

/-- Mao's Lemmas 5.1–5.3 give the pointwise equality for the prescribed function. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n p u hw
  simp only [maoFoataWord_eq_canonicalWord] at hw
  have hdes : maoDesc (canonicalWord u) = maoDesc (canonicalWord p) := by
    rw [hw, maoDesc_reverse_complement]
  rw [maoDesc_canonical_word, maoDesc_canonical_word] at hdes
  have hweak := maoWexc_add_antiexc p
  rw [maoExc_inverse, hdes]
  omega
