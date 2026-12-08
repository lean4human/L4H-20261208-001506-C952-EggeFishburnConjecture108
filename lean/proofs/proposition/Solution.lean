-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.FishburnTenSeven.FishburnTenSevenACEquiv
import D5.S3.Combinatorics.FishburnTenSeven.FishburnTenSevenClasses

/-!
The four avoidance conditions cut out the intersection of Egge's first and third
classes from Conjecture 10.7. At each peak, the corresponding words are determined
by the counts of J, D and I. The decreasing permutation supplies one extra term.
-/

open D5.S3.Combinatorics
open Nonnesting Fishburn.FishburnDefs FishburnTenSeven
open FishburnTenSevenACEquiv FishburnTenSevenClasses
open FishburnTenSevenWords FishburnTenSevenWords.Letter FishburnTenSevenWordEncoding

private theorem occurs_iff (pattern p : List ℕ) :
    EggeFishburnTenEight.occurs pattern p ↔ NonnestingDefs.Occurs pattern p := by
  simp [EggeFishburnTenEight.occurs, NonnestingDefs.Occurs, NonnestingDefs.letters,
    ArrowWilfDefs.Contains]

private abbrev firstClass (n : ℕ) :=
  avoiders n [[1, 3, 2, 4], [2, 1, 4, 3], [1, 4, 2, 3]]

private abbrev thirdClass (n : ℕ) :=
  avoiders n [[1, 3, 2, 4], [1, 4, 2, 3], [3, 1, 2, 4]]

private theorem four_avoiders_eq (n : ℕ) :
    EggeFishburnTenEight.avoiders n
      [[1, 3, 2, 4], [2, 1, 4, 3], [1, 4, 2, 3], [3, 1, 2, 4]] =
      firstClass n ∩ thirdClass n := by
  ext p
  change (_ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, occurs_iff, EggeFishburnTenEight.isFishburn, IsFishburn]
  tauto

private abbrev commonWords (k : ℕ) := languageA k ∩ languageC k

private theorem before_ofFn {k : ℕ} (f : Fin k → Letter) {a b : Letter} (hab : a ≠ b) :
    Before a b (List.ofFn f) ↔
      ∀ x y : Fin k, f x = a → f y = b → x.val < y.val := by
  simp only [Before, List.pairwise_ofFn]
  constructor
  · intro h x y hx hy
    rcases lt_trichotomy x.val y.val with hlt | heq | hgt
    · exact hlt
    · have hxy : x = y := Fin.ext heq
      exact (hab (hx.symm.trans (hxy ▸ hy))).elim
    · exact ((h (show y < x from hgt)).elim (fun hbad => hbad hy)
        (fun hbad => hbad hx)).elim
  · intro h x y hxy
    by_cases hx : f x = b
    · right
      intro hy
      exact (Nat.not_lt_of_ge (Nat.le_of_lt hxy)) (h y x hy hx)
    · exact Or.inl hx

private theorem sorted_selected {k : ℕ} (f : Fin k → Letter) (letter : Letter) :
    (((List.finRange k).filter (fun x => decide (f x = letter))).map
      (fun x => x.val + 2)).Pairwise (· < ·) := by
  have hsorted : (List.ofFn (fun x : Fin k => x.val + 2)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ hlt => by omega)
  rw [List.ofFn_eq_map, List.pairwise_map] at hsorted
  exact (hsorted.filter _).map _ (fun _ _ hlt => hlt)

private theorem mem_decreasing {k v : ℕ} (f : Fin k → Letter) :
    v ∈ (blocks f).1 ↔ ∃ x : Fin k, f x = d ∧ x.val + 2 = v := by
  simp [blocks]

private theorem mem_increasing {k v : ℕ} (f : Fin k → Letter) :
    v ∈ (blocks f).2.1 ↔ ∃ x : Fin k, f x = i ∧ x.val + 2 = v := by
  simp [blocks]

private theorem mem_trailing {k v : ℕ} (f : Fin k → Letter) :
    v ∈ (blocks f).2.2 ↔ ∃ x : Fin k, f x = j ∧ x.val + 2 = v := by
  simp [blocks]

private theorem reconstruct_mem_third {n k : ℕ} (f : Fin k → Letter)
    (hperm : (reconstruct n f).Perm (List.range' 1 n))
    (hchain : (List.ofFn f).IsChain (fun x y => x ≠ j ∨ y ≠ i)) :
    reconstruct n f ∈ thirdClass n ↔ Before d i (List.ofFn f) := by
  -- The leading entries above the peak do not impose any D-before-I constraint.
  let upper := (List.range' (k + 3) (n - (k + 2))).reverse
  let decreasing := upper ++ (blocks f).1
  have hdec : decreasing.Pairwise (· > ·) := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_reverse.mpr ?_, List.pairwise_reverse.mpr (sorted_selected f d), ?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro x y hx hy hxy
      simp only [List.getElem_range']
      omega
    · intro x hx y hy
      have hx' := List.mem_range'_1.mp (List.mem_reverse.mp hx)
      obtain ⟨z, _, rfl⟩ := (mem_decreasing f).mp hy
      have := z.isLt
      omega
  have hinc : (blocks f).2.1.Pairwise (· < ·) := sorted_selected f i
  have htrail : (blocks f).2.2.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (sorted_selected f j)
  have hmax : ∀ v ∈ (blocks f).2.1 ++ (blocks f).2.2, v < k + 2 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨x, _, rfl⟩ := (mem_increasing f).mp hv
      exact Nat.add_lt_add_right x.isLt 2
    · obtain ⟨x, _, rfl⟩ := (mem_trailing f).mp hv
      exact Nat.add_lt_add_right x.isLt 2
  have hnoNext : ∀ v ∈ (blocks f).2.2, v + 1 ∉ (blocks f).2.1 := by
    intro v hv hnext
    obtain ⟨x, hx, rfl⟩ := (mem_trailing f).mp hv
    obtain ⟨y, hy, heq⟩ := (mem_increasing f).mp hnext
    have hidx : y.val = x.val + 1 := by omega
    have hbound : x.val + 1 < (List.ofFn f).length := by
      rw [List.length_ofFn, ← hidx]
      exact y.isLt
    have hrel := List.isChain_iff_getElem.mp hchain x.val hbound
    simp only [List.getElem_ofFn] at hrel
    have hsame : (⟨x.val + 1, by have := y.isLt; omega⟩ : Fin k) = y := Fin.ext hidx.symm
    simp [hx, hsame, hy] at hrel
  change (decreasing ++ 1 :: ((blocks f).2.1 ++ (k + 2) :: (blocks f).2.2)) ∈
    thirdClass n ↔ _
  rw [(shape_classes_iff n decreasing _ _ (k + 2) hperm hdec hinc htrail hmax).2,
    and_iff_right hnoNext, before_ofFn f (by decide : d ≠ i)]
  constructor
  · intro h x y hx hy
    have hxd := (mem_decreasing f).mpr ⟨x, hx, rfl⟩
    have hyi := (mem_increasing f).mpr ⟨y, hy, rfl⟩
    have hlt := h _ (List.mem_append_right _ hxd) (Nat.add_lt_add_right x.isLt 2) _ hyi
    omega
  · intro h x hx hlow y hy
    obtain ⟨b, hb, rfl⟩ := (mem_increasing f).mp hy
    rcases List.mem_append.mp hx with hx | hx
    · have hx' := List.mem_range'_1.mp (List.mem_reverse.mp hx)
      omega
    · obtain ⟨a, ha, rfl⟩ := (mem_decreasing f).mp hx
      exact Nat.add_lt_add_right (h a b ha hb) 2

private theorem third_iff_word {n k : ℕ} (w : languageA k)
    (hperm : (reconstruct n (fun x : Fin k => w.val.getD x.val d)).Perm (List.range' 1 n)) :
    reconstruct n (fun x : Fin k => w.val.getD x.val d) ∈ thirdClass n ↔
      w.val ∈ languageC k := by
  have hw : (List.ofFn (fun x : Fin k => w.val.getD x.val d)) = w.val := by
    apply List.ext_getElem (by simp [w.property.1])
    intro idx _ hi
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
  rw [reconstruct_mem_third _ hperm (by rw [hw]; exact w.property.2.1), hw]
  exact ⟨fun hb => ⟨w.property.1, w.property.2.1, hb⟩, fun h => h.2.2⟩

private abbrev peakType (n : ℕ) := {m : ℕ // 2 ≤ m ∧ m ≤ n}

private theorem intersection_equiv (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((firstClass n ∩ thirdClass n : Set (List ℕ)) ≃
      (Unit ⊕ Σ m : peakType n, commonWords (m.val - 2))) := by
  obtain ⟨e, hdescending, hreconstruct⟩ := ac_equivalence false n hn
  obtain ⟨eThird, hdescendingThird, _⟩ := ac_equivalence true n hn
  let decode (p : Unit ⊕ Σ m : peakType n, commonWords (m.val - 2)) :
      ACParameters false n :=
    match p with
    | .inl u => .inl u
    | .inr ⟨m, w⟩ => .inr ⟨m, ⟨w.val, w.property.1⟩⟩
  have hthird (p : Unit ⊕ Σ m : peakType n, commonWords (m.val - 2)) :
      (e.symm (decode p)).val ∈ thirdClass n := by
    rcases p with ⟨⟨⟩⟩ | ⟨m, w⟩
    · change (e.symm (.inl ())).val ∈ thirdClass n
      rw [hdescending, ← hdescendingThird]
      exact (eThird.symm (.inl ())).property
    · change (e.symm (.inr ⟨m, ⟨w.val, w.property.1⟩⟩)).val ∈ thirdClass n
      rw [hreconstruct]
      have hp := (e.symm (.inr ⟨m, ⟨w.val, w.property.1⟩⟩)).property.1
      rw [hreconstruct] at hp
      exact (third_iff_word ⟨w.val, w.property.1⟩ hp).mpr w.property.2
  have hinj : Function.Injective decode := by
    rintro (u | ⟨m, w⟩) (v | ⟨m', w'⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · have hs := Sum.inr.inj h
      have hm : m = m' := congrArg Sigma.fst hs
      subst m'
      exact congrArg (fun word : commonWords (m.val - 2) =>
        (Sum.inr ⟨m, word⟩ : Unit ⊕ Σ m : peakType n, commonWords (m.val - 2)))
        (Subtype.ext (congrArg (fun x : languageA (m.val - 2) => x.val)
          (Sigma.mk.inj_iff.mp hs).2.eq))
  refine ⟨(Equiv.ofBijective (fun p => ⟨(e.symm (decode p)).val,
    (e.symm (decode p)).property, hthird p⟩) ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    exact hinj (e.symm.injective (Subtype.ext
      (congrArg (fun x : ↥(firstClass n ∩ thirdClass n) => x.val) hpq)))
  · intro p
    let a : firstClass n := ⟨p.val, p.property.1⟩
    have hback : e.symm (e a) = a := e.symm_apply_apply a
    rcases h : e a with u | ⟨m, w⟩
    · refine ⟨.inl u, Subtype.ext ?_⟩
      change (e.symm (.inl u)).val = p.val
      rw [← h, hback]
    · have hp := (e.symm (.inr ⟨m, w⟩)).property.1
      rw [hreconstruct] at hp
      have hc : (e.symm (.inr ⟨m, w⟩)).val ∈ thirdClass n := by
        rw [← h, hback]
        exact p.property.2
      rw [hreconstruct] at hc
      have hw := (third_iff_word w hp).mp hc
      refine ⟨.inr ⟨m, ⟨w.val, w.property, hw⟩⟩, Subtype.ext ?_⟩
      change (e.symm (.inr ⟨m, w⟩)).val = p.val
      rw [← h, hback]

private def wordRank (hasD : Bool) : Letter → ℕ
  | .j => if hasD then 0 else 1
  | .d => if hasD then 1 else 2
  | .i => if hasD then 2 else 0

private theorem wordRank_injective (hasD : Bool) : Function.Injective (wordRank hasD) := by
  intro x y h
  cases hasD <;> cases x <;> cases y <;> simp [wordRank] at h ⊢

private def runWord (a b c : ℕ) : List Letter :=
  if b = 0 then List.replicate c i ++ List.replicate a j
  else (List.replicate a j ++ List.replicate b d) ++ List.replicate c i

-- A D separates every J from every I when D occurs.
private theorem before_ji_of_mem_d {w : List Letter} (hd : d ∈ w)
    (hjd : Before j d w) (hdi : Before d i w) : Before j i w := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem hd
  have hleft : i ∉ left := fun hi =>
    (List.pairwise_append.mp hdi).2.2 i hi d (by simp) |>.elim
      (fun h => h rfl) (fun h => h rfl)
  have hright : j ∉ right := fun hj =>
    (List.pairwise_cons.mp (List.pairwise_append.mp hjd).2.1).1 j hj |>.elim
      (fun h => h rfl) (fun h => h rfl)
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro x y hx hy _
    exact Or.inl (fun heq => hleft (heq ▸ List.getElem_mem hx))
  · apply List.pairwise_iff_getElem.mpr
    intro x y hx hy _
    exact Or.inr (fun heq => by
      have hj : j ∈ d :: right := heq ▸ List.getElem_mem hy
      exact hright (by simpa using hj))
  · intro x hx y hy
    exact Or.inl (fun heq => hleft (heq ▸ hx))

private theorem common_word_sorted {k : ℕ} (w : commonWords k) :
    w.val.Pairwise (fun x y =>
      wordRank (decide (d ∈ w.val)) x ≤ wordRank (decide (d ∈ w.val)) y) := by
  by_cases hd : d ∈ w.val
  · simp only [hd, decide_true]
    have hjd := w.property.1.2.2
    have hdi := w.property.2.2.2
    have hji := before_ji_of_mem_d hd hjd hdi
    exact (hjd.and (hdi.and hji)).imp (by
      intro x y h
      cases x <;> cases y <;> simp [wordRank] at h ⊢)
  · simp only [hd, decide_false]
    -- With only I and J, every permitted adjacent pair is increasing in rank.
    have hchain : w.val.IsChain (fun x y => wordRank false x ≤ wordRank false y) := by
      apply List.IsChain.imp_of_mem_imp _ w.property.1.2.1
      intro x y hx hy h
      cases x <;> cases y <;> simp_all [wordRank]
    exact List.pairwise_map.mp
      (List.isChain_iff_pairwise.mp ((List.isChain_map (wordRank false)).mpr hchain))

private theorem run_word_sorted (a b c : ℕ) :
    (runWord a b c).Pairwise (fun x y =>
      wordRank (decide (b ≠ 0)) x ≤ wordRank (decide (b ≠ 0)) y) := by
  by_cases hb : b = 0 <;>
    simp [runWord, hb, wordRank, List.pairwise_append, List.mem_replicate]

private theorem run_word_valid (a b c : ℕ) : runWord a b c ∈ commonWords (a + b + c) := by
  have hlen : (runWord a b c).length = a + b + c := by
    by_cases hb : b = 0 <;> simp [runWord, hb] <;> omega
  have hgood : (runWord a b c).IsChain (fun x y => x ≠ j ∨ y ≠ i) ∧
      Before j d (runWord a b c) ∧ Before d i (runWord a b c) := by
    by_cases hb : b = 0 <;>
      simp [runWord, hb, Before, List.isChain_append, List.head?_replicate,
        List.getLast?_replicate, List.pairwise_append, List.mem_replicate,
        List.isChain_replicate_of_rel]
  exact ⟨⟨hlen, hgood.1, hgood.2.1⟩, ⟨hlen, hgood.1, hgood.2.2⟩⟩

private theorem run_word_counts (a b c : ℕ) :
    ((runWord a b c).count j, (runWord a b c).count d, (runWord a b c).count i) =
      (a, b, c) := by
  by_cases hb : b = 0 <;> simp [runWord, hb, List.count_append, List.count_replicate]

private abbrev compositions (k : ℕ) := {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k}

private theorem counts_add (w : List Letter) :
    w.count j + w.count d + w.count i = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp at * <;> omega

private def wordEquiv (k : ℕ) : commonWords k ≃ compositions k where
  toFun w := ⟨(w.val.count j, w.val.count d, w.val.count i),
    (counts_add w.val).trans w.property.1.1⟩
  invFun t := ⟨runWord t.val.1 t.val.2.1 t.val.2.2, by
    simpa only [t.property] using run_word_valid t.val.1 t.val.2.1 t.val.2.2⟩
  left_inv w := by
    apply Subtype.ext
    change runWord (w.val.count j) (w.val.count d) (w.val.count i) = w.val
    have hs := common_word_sorted w
    have hr := run_word_sorted (w.val.count j) (w.val.count d) (w.val.count i)
    have hmem : (w.val.count d ≠ 0) ↔ d ∈ w.val := by simp [List.count_eq_zero]
    simp only [hmem] at hr
    refine List.Perm.eq_of_pairwise (le := fun x y =>
      wordRank (decide (d ∈ w.val)) x ≤ wordRank (decide (d ∈ w.val)) y) ?_ hr hs ?_
    · intro _ _ _ _ hxy hyx
      exact wordRank_injective _ (Nat.le_antisymm hxy hyx)
    · apply List.perm_iff_count.mpr
      intro x
      have hc := run_word_counts (w.val.count j) (w.val.count d) (w.val.count i)
      cases x
      · exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hc
      · exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) hc
      · exact congrArg (fun t : ℕ × ℕ × ℕ => t.1) hc
  right_inv t := Subtype.ext (run_word_counts _ _ _)

-- Fix the sum of the J and D counts, then choose the J count.
private def compositionPartialSumEquiv (k : ℕ) :
    compositions k ≃ Σ s : Fin (k + 1), Fin (s.val + 1) where
  toFun t :=
    ⟨⟨t.val.1 + t.val.2.1, by have := t.property; omega⟩, ⟨t.val.1, by dsimp; omega⟩⟩
  invFun x := ⟨(x.2.val, x.1.val - x.2.val, k - x.1.val), by
    have hs := x.1.isLt
    have ha := x.2.isLt
    dsimp
    omega⟩
  left_inv := by
    rintro ⟨⟨a, b, c⟩, habc⟩
    apply Subtype.ext
    change (a, a + b - a, k - (a + b)) = (a, b, c)
    dsimp at habc
    simp [show k - (a + b) = c by omega]
  right_inv := by
    rintro ⟨s, a⟩
    have ha := a.isLt
    refine Sigma.ext (Fin.ext (show a.val + (s.val - a.val) = s.val by omega)) ?_
    apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
    rfl

private theorem common_word_card (k : ℕ) : Nat.card (commonWords k) = (k + 2).choose 2 := by
  rw [Nat.card_congr ((wordEquiv k).trans (compositionPartialSumEquiv k)), Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => s + 1)]
  simpa only [Nat.choose_one_right] using Nat.sum_range_add_choose k 1

private theorem avoider_card (n : ℕ) (hn : 1 ≤ n) :
    (firstClass n ∩ thirdClass n).ncard = 1 + (n + 1).choose 3 := by
  let : Finite (peakType n) := (Set.finite_Icc 2 n).to_subtype
  let : Fintype (peakType n) := Fintype.ofFinite _
  let (k : ℕ) : Finite (commonWords k) :=
    Finite.of_equiv _ ((wordEquiv k).trans (compositionPartialSumEquiv k)).symm
  obtain ⟨e⟩ := intersection_equiv n hn
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sum, Nat.card_unique, Nat.card_sigma]
  simp only [common_word_card]
  have hsum : ∑ m : peakType n, (m.val - 2 + 2).choose 2 = ∑ m : peakType n, m.val.choose 2 := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.sub_add_cancel m.property.1]
  rw [hsum, ← Finset.sum_subtype (Finset.Icc 2 n) (fun _ => Finset.mem_Icc)
    (fun m => m.choose 2), Nat.sum_Icc_choose]

private theorem six_choose_three (n : ℕ) (hn : 1 ≤ n) :
    (6 : ℤ) * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * n * ((n : ℤ) - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 3
  rw [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ (n + 1) 2,
    Nat.descFactorial_succ (n + 1) 1, Nat.descFactorial_one,
    show n + 1 - 2 = n - 1 by omega, Nat.add_sub_cancel] at h
  have hcast : ((↑((n - 1) * (n * (n + 1))) : ℤ)) =
      (↑(6 * (n + 1).choose 3) : ℤ) := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast [Nat.cast_sub hn] at hcast
  calc
    (6 : ℤ) * ((n + 1).choose 3 : ℤ) = ((n : ℤ) - 1) * (n * ((n : ℤ) + 1)) := hcast.symm
    _ = ((n : ℤ) + 1) * n * ((n : ℤ) - 1) := by ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  rw [four_avoiders_eq, avoider_card n hn, Nat.cast_add, Nat.cast_one, mul_add,
    six_choose_three n hn]
  ring
