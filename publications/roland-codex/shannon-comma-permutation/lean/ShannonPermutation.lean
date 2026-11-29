import OMAStatements.S_oeis_a369303

/-! A kernel proof of the permutation assertion in OEIS A369303.
The finite fixed-point assertion is a separate conjunct in the Left to Solve statement. -/

namespace CommaPrefix
open OMA.S_oeis_a369303

def query (L : List ℕ) : ℕ :=
  ct (L.getD (L.length - 2) 0) (L.getLastD 0)

def hasWord (n w : ℕ) : Bool :=
  decide (Nat.digits 10 w <:+: Nat.digits 10 n)

theorem hasWord_iff (n w : ℕ) : hasWord n w = true ↔ Contains n w := by
  simp [hasWord, Contains]

/-- Every positive eligible value below the cursor has already been used. -/
def CursorValid (L : List ℕ) (w lo : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x < lo → Contains x w → x ∈ L

/-- Check only the as yet unverified window, with the upper endpoint excluded. -/
def window (L : List ℕ) (w lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun i => ! hasWord (lo+i) w || L.contains (lo+i))

lemma window_sound {L : List ℕ} {w lo hi : ℕ}
    (h : window L w lo hi = true) {x : ℕ} (hlo : lo ≤ x) (hhi : x < hi)
    (hw : Contains x w) : x ∈ L := by
  have hx : x-lo ∈ List.range (hi-lo) := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (x-lo) hx
  have he : lo+(x-lo)=x := by omega
  rw [he, (hasWord_iff x w).2 hw] at hh
  simpa using hh

lemma cursor_initial (L : List ℕ) (w : ℕ) : CursorValid L w 1 := by
  intro x hx hlt
  omega

lemma cursor_monotone {L L' : List ℕ} {w lo : ℕ}
    (h : CursorValid L w lo) (hs : L ⊆ L') : CursorValid L' w lo := by
  intro x hx hlt hw
  exact hs (h x hx hlt hw)

lemma cursor_advance {L : List ℕ} {w lo hi : ℕ}
    (hc : CursorValid L w lo) (hw : window L w lo hi = true) :
    CursorValid (L ++ [hi]) w (hi+1) := by
  intro x hx hlt hm
  by_cases he : x=hi
  · simp [he]
  apply List.mem_append_left
  by_cases hlo : x < lo
  · exact hc x hx hlo hm
  · exact window_sound hw (by omega) (by omega) hm

/-- An accepted candidate and a checked gap above a valid cursor prove the
exact minimum in the official noncomputable sequence rule. -/
theorem next_eq_of_witness {L : List ℕ} {lo m : ℕ} (hc : CursorValid L (query L) lo)
    (hh : window L (query L) lo m = true) (hp : 1 ≤ m)
    (hn : m ∉ L) (hm : Contains m (query L)) : next L = m := by
  let S : Set ℕ := {x | 1 ≤ x ∧ x ∉ L ∧ Contains x (query L)}
  have hS : m ∈ S := ⟨hp, hn, hm⟩
  change sInf S = m
  apply le_antisymm (Nat.sInf_le hS)
  by_contra! hlt
  obtain ⟨hx, hnot, hword⟩ := Nat.sInf_mem ⟨m, hS⟩
  apply hnot
  by_cases hbelow : sInf S < lo
  · exact hc _ hx hbelow hword
  · exact window_sound hh (by omega) hlt hword

theorem witness_step {L : List ℕ} {lo m : ℕ}
    (hc : CursorValid L (query L) lo)
    (hh : window L (query L) lo m = true) (hp : 1 ≤ m)
    (hnew : L.contains m = false) (hmatch : hasWord m (query L) = true) :
    next L = m :=
  next_eq_of_witness hc hh hp (by simpa using hnew) ((hasWord_iff _ _).1 hmatch)

example : next [1,2] = 12 :=
  witness_step (L := [1,2]) (m := 12) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

example : next [1,2,12] = 21 :=
  witness_step (L := [1,2,12]) (m := 21) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

example : next [1,2,12,21,22] = 112 :=
  witness_step (L := [1,2,12,21,22]) (m := 112) (cursor_initial _ _) (by decide) (by decide) (by decide) (by decide)

lemma terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.length_append, ih]
    simp only [List.length_singleton]

lemma terms_prefix {i j : ℕ} (h : i ≤ j) : terms i <+: terms j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.prefix_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with he | hlt
    · subst i
      exact List.prefix_rfl
    · rw [terms]
      exact (ih (by omega)).trans (List.prefix_append _ _)

lemma prefix_getD {l l' : List ℕ} (hpre : l <+: l') {i : ℕ} (hi : i < l.length) :
    l'.getD i 0 = l.getD i 0 := by
  obtain ⟨s, h⟩ := hpre
  rw [← h]
  exact List.getD_append l s 0 i hi

/-- A verified list of k+2 terms suffices to identify every positive
official a(n) in its index range, including the last two entries. -/
theorem value_of_prefix {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k+2) :
    a n = (terms k).getD (n-1) 0 := by
  unfold a
  rcases le_total k n with h | h
  · exact prefix_getD (terms_prefix h) (by rw [terms_length]; omega)
  · exact (prefix_getD (terms_prefix h) (by rw [terms_length]; omega)).symm

/-- A checked occurrence timestamp in a full data table may testify that a
value was already used, without testing membership by scanning the prefix. -/
theorem used_of_time {pref data : List ℕ} (hp : pref <+: data) {i x : ℕ}
    (hi : i < pref.length) (hx : data.getD i 0 = x) : x ∈ pref := by
  rw [prefix_getD hp hi, List.getD_eq_getElem _ _ hi] at hx
  exact hx ▸ List.getElem_mem hi

/-- The finite part of the official conjecture reduces to an exact check of
the first 7052 values; no extra lookahead steps are needed. -/
theorem fixed_set_of_prefix {L : List ℕ} (hL : terms 7050 = L) :
    {n : ℕ | 1 ≤ n ∧ n ≤ 7052 ∧ a n = n} =
      (((Finset.Icc 1 7052).filter fun n => L.getD (n-1) 0 = n) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hb, he⟩
    have hv := value_of_prefix (k := 7050) hn hb
    exact ⟨⟨hn,hb⟩, (hv.trans (congrArg (fun T : List ℕ => T.getD (n-1) 0) hL)).symm.trans he⟩
  · rintro ⟨⟨hn,hb⟩,he⟩
    have hv := value_of_prefix (k := 7050) hn hb
    exact ⟨hn,hb,hv.trans ((congrArg (fun T : List ℕ => T.getD (n-1) 0) hL).trans he)⟩


end CommaPrefix

namespace CommaLeading
open OMA.S_oeis_a369303

private theorem lead_as_last {x : ℕ} (hx : 0 < x) :
    lead x = (Nat.digits 10 x).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne') := by
  simp [lead, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')]

/-- The official first digit of a positive input is a nonzero decimal digit. -/
theorem lead_bounds {x : ℕ} (hx : 0 < x) : 1 ≤ lead x ∧ lead x ≤ 9 := by
  rw [lead_as_last hx]
  exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne'),
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) (List.getLast_mem _))⟩

/-- The first digit, read as its own decimal word, occurs in the input. -/
theorem contains_lead {x : ℕ} (hx : 0 < x) : Contains x (lead x) := by
  obtain ⟨hpos, hbound⟩ := lead_bounds hx
  unfold Contains
  rw [Nat.digits_of_lt 10 _ (by omega) (by omega), List.singleton_infix_iff, lead_as_last hx]
  exact List.getLast_mem _

/-- Each half-open decimal block of length 10^r has its indicated leading digit. -/
theorem lead_of_interval {h v r : ℕ} (hh : 1 ≤ h) (hd : h ≤ 9)
    (hlo : h*10^r ≤ v) (hhi : v < (h+1)*10^r) : lead v = h := by
  induction r generalizing v with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hlo hhi
    have he : v = h := by omega
    subst v
    simp [lead, Nat.digits_of_lt 10 h (by omega) (by omega)]
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc] at hlo hhi
    have hpow : 0 < (10:ℕ)^r := by positivity
    have hmul : 0 < h*10^r := Nat.mul_pos hh hpow
    have hv : 0 < v := by omega
    have hdiv : 0 < v/10 := by omega
    rw [lead_as_last hv, Nat.digits_getLast v (by decide) _ (Nat.digits_ne_nil_iff_ne_zero.mpr hdiv.ne'),
        ← lead_as_last hdiv]
    exact ih (by omega) (by omega)

/-- A trailing zero followed by a value in the block of m's leading digit
produces a one-digit official query contained in m. -/
theorem contains_ct_of_interval {m x v r : ℕ} (hm : 0 < m) (hx : x % 10 = 0)
    (hlo : lead m * 10^r ≤ v) (hhi : v < (lead m+1)*10^r) : Contains m (ct x v) := by
  obtain ⟨hl, hu⟩ := lead_bounds hm
  simpa [ct, hx, lead_of_interval hl hu hlo hhi] using contains_lead hm

/-- All queries with positive second input are positive and at most two digits. -/
theorem ct_bounds (x : ℕ) {v : ℕ} (hv : 0 < v) : 0 < ct x v ∧ ct x v < 100 := by
  obtain ⟨h₁, h₂⟩ := lead_bounds hv
  have hx : x%10 < 10 := Nat.mod_lt _ (by decide)
  unfold ct
  omega

/-- Every positive one- or two-digit word can be covered by a two-digit block.
For a single digit w, the number 10+w has low-order digit w. -/
theorem two_digit_cover {w : ℕ} (hp : 0 < w) (hw : w < 100) :
    ∃ p, 10 ≤ p ∧ p < 100 ∧ Contains p w := by
  by_cases ht : w < 10
  · refine ⟨w+10, by omega, by omega, ?_⟩
    have hd := Nat.digits_append_digits (b := 10) (n := w) (m := 1) (by decide)
    rw [Nat.digits_of_lt 10 w hp.ne' ht] at hd
    simp only [List.length_singleton, pow_one, Nat.mul_one] at hd
    unfold Contains
    rw [← hd, Nat.digits_of_lt 10 w hp.ne' ht]
    exact List.infix_append_left
  · exact ⟨w, by omega, hw, List.infix_rfl⟩

end CommaLeading

namespace CommaCoverage
open OMA.S_oeis_a369303 CommaPrefix

/-- Appending enough digits above a prescribed word gives an eligible fresh positive integer. -/
theorem fresh_word (L : List ℕ) (w : ℕ) :
    ∃ x, 1 ≤ x ∧ x ∉ L ∧ Contains x w := by
  let t := L.sum + 1
  let b := 10 ^ (Nat.digits 10 w).length
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : t ≤ b*t := Nat.le_mul_of_pos_left t hb
  refine ⟨w + b*t, by dsimp [t] at *; omega, ?_, ?_⟩
  · intro hm
    have h := List.le_sum_of_mem hm
    dsimp [t] at *
    omega
  · unfold Contains
    rw [← Nat.digits_append_digits (b := 10) (m := t) (n := w) (by decide)]
    exact List.infix_append_left

/-- The actual infimum is attained at every step, even off the canonical sequence. -/
theorem next_spec (L : List ℕ) :
    1 ≤ next L ∧ next L ∉ L ∧ Contains (next L) (query L) := by
  let S : Set ℕ := {x | 1 ≤ x ∧ x ∉ L ∧ Contains x (query L)}
  exact Nat.sInf_mem (s := S) (fresh_word L (query L))

theorem terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp at hy
    exact (next_spec _).2.1 (hy ▸ hxy ▸ hx)

theorem terms_positive (k : ℕ) {x : ℕ} (hx : x ∈ terms k) : 1 ≤ x := by
  induction k with
  | zero => simp [terms] at hx; omega
  | succ k ih =>
    rw [terms, List.mem_append] at hx
    obtain h | h := hx
    · exact ih h
    · simpa [List.mem_singleton.mp h] using (next_spec (terms k)).1

theorem positive : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  rw [value_of_prefix (k := n) hn (by omega), List.getD_eq_getElem _ _ (by rw [terms_length]; omega)]
  exact terms_positive _ (List.getElem_mem _)

theorem injective_on_positive : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := max i j
  have h₁ : i ≤ k := le_max_left _ _
  have h₂ : j ≤ k := le_max_right _ _
  rw [value_of_prefix (k := k) hi (by omega), value_of_prefix (k := k) hj (by omega),
      List.getD_eq_getElem _ _ (by rw [terms_length]; omega),
      List.getD_eq_getElem _ _ (by rw [terms_length]; omega)] at he
  have := (terms_nodup k).getElem_inj_iff.mp he
  omega

theorem value_next (k : ℕ) : a (k+3) = next (terms k) := by
  rw [value_of_prefix (k := k+1) (by omega) (by omega), terms,
    List.getD_append_right _ _ _ _ (by rw [terms_length]; omega)]
  simp [terms_length]

private theorem last_value (k : ℕ) : (terms k).getLastD 0 = (terms k).getD (k+1) 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
    simp [terms_length]

theorem query_at (k : ℕ) : query (terms k) = ct (a (k+1)) (a (k+2)) := by
  rw [value_of_prefix (k := k) (show 1 ≤ k+1 by omega) (by omega),
      value_of_prefix (k := k) (show 1 ≤ k+2 by omega) (by omega)]
  unfold query
  rw [last_value]
  simp [terms_length]

/-- At least m eligible queries in the indicated horizon force an occurrence of m
by the last selected output. Step k uses inputs a(k+1),a(k+2) and produces a(k+3). -/
theorem occurs_by_of_many_queries {m N : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hs : ∀ k ∈ S, k < N ∧ Contains m (ct (a (k+1)) (a (k+2))))
    (hc : m ≤ S.card) : ∃ n, 1 ≤ n ∧ n ≤ N+2 ∧ a n = m := by
  classical
  by_contra h
  have absent (k : ℕ) (hk : k ≤ N) : m ∉ terms k := by
    intro hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    have hil := hi
    rw [terms_length] at hil
    apply h
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [value_of_prefix (k := k) (by omega) (by omega)]
    change (terms k).getD i 0 = m
    rwa [List.getD_eq_getElem _ _ hi]
  let f := fun k => a (k+3)
  have hf : Set.MapsTo f (S : Set ℕ) (Finset.Icc 1 (m-1) : Finset ℕ) := by
    intro k hk
    obtain ⟨hkN, hw⟩ := hs k hk
    have hel : m ∈ {x | 1 ≤ x ∧ x ∉ terms k ∧ Contains x (query (terms k))} :=
      ⟨hm, absent k (by omega), by rwa [query_at]⟩
    have hle : next (terms k) ≤ m := Nat.sInf_le hel
    have hv := value_next k
    have hne : a (k+3) ≠ m := fun e => h ⟨k+3, by omega, by omega, e⟩
    apply Finset.mem_Icc.mpr
    exact ⟨positive (show 1 ≤ k+3 by omega), by dsimp [f]; omega⟩
  have hi : Set.InjOn f S := by
    intro i _ j _ hij
    have eq := injective_on_positive (show 1 ≤ i+3 by omega) (show 1 ≤ j+3 by omega) hij
    omega
  have hcard := Finset.card_le_card_of_injOn f hf hi
  rw [Nat.card_Icc] at hcard
  omega

/-- To prove the permutation clause of the parent it suffices to produce
sufficiently many matching queries, with no assumption on injectivity or positivity. -/
theorem bijOn_of_many_queries
    (h : ∀ m : ℕ, 1 ≤ m → ∃ (N : ℕ) (S : Finset ℕ), m ≤ S.card ∧
      ∀ k ∈ S, k < N ∧ Contains m (ct (a (k+1)) (a (k+2)))) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨positive, injective_on_positive, ?_⟩
  intro m hm
  obtain ⟨N, S, hs, hq⟩ := h m hm
  obtain ⟨n, hn, _, he⟩ := occurs_by_of_many_queries hm S hq hs
  exact ⟨n, hn, he⟩

/-- A uniform exception-count bound converts directly into an upper bound on a
canonical term. The exception set may include values outside the test interval. -/
theorem value_le_of_few_exceptions (k D : ℕ) (E : Finset ℕ) (hE : E.card ≤ D)
    (hcover : ∀ x : ℕ, 1 ≤ x → x ≤ k+3+D →
      Contains x (ct (a (k+1)) (a (k+2))) ∨ x ∈ E) :
    a (k+3) ≤ k+3+D := by
  classical
  by_contra! hlarge
  rw [value_next] at hlarge
  have sub : Finset.Icc 1 (k+3+D) ⊆ (terms k).toFinset ∪ E := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
    rcases hcover x hx₁ hx₂ with hw | hbad
    · by_cases used : x ∈ terms k
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr used)
      · have hel : x ∈ {t | 1 ≤ t ∧ t ∉ terms k ∧ Contains t (query (terms k))} :=
          ⟨hx₁, used, by rwa [query_at]⟩
        have hle : next (terms k) ≤ x := Nat.sInf_le hel
        omega
    · exact Finset.mem_union_right _ hbad
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, List.toFinset_card_of_nodup (terms_nodup k), terms_length] at hcard
  omega

end CommaCoverage

namespace CommaBlocks
open OMA.S_oeis_a369303

private lemma div10_suffix (n : ℕ) : Nat.digits 10 (n / 10) <:+ Nat.digits 10 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_def' (n := n) (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
    exact ⟨[n % 10], rfl⟩

theorem lift_word {n w : ℕ} (h : Contains (n / 100) w) : Contains n w := by
  have hs := (div10_suffix (n / 10)).trans (div10_suffix n)
  rw [Nat.div_div_eq_div_mul] at hs
  exact h.trans hs.isInfix

theorem low_pair {n p : ℕ} (hp : 10 ≤ p) (he : n % 100 = p) : Contains n p := by
  have hp' : p < 100 := he ▸ Nat.mod_lt _ (by decide)
  unfold Contains
  rw [Nat.digits_def' (n := p) (by decide) (by omega),
      Nat.digits_of_lt 10 (p / 10) (by omega) (by omega),
      Nat.digits_def' (n := n) (by decide) (by omega),
      Nat.digits_def' (n := n / 10) (by decide) (by omega)]
  have h₁ : p % 10 = n % 10 := by omega
  have h₂ : p / 10 = n / 10 % 10 := by omega
  exact ⟨[], Nat.digits 10 (n / 10 / 10), by simp [h₁,h₂]⟩

def avoiding (p start : ℕ) : ℕ → Finset ℕ
  | 0 => {start}
  | k + 1 =>
    (((avoiding p start k).product ((Finset.range 100).erase p)).image
      (fun qr => 100 * qr.1 + qr.2))

theorem avoiding_bound {p : ℕ} (hp : p < 100) (start k : ℕ) :
    (avoiding p start k).card ≤ 99 ^ k := by
  induction k with
  | zero => simp [avoiding]
  | succ k ih =>
    have hd : ((Finset.range 100).erase p).card = 99 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]
    unfold avoiding
    exact Finset.card_image_le.trans (by rw [Finset.product_eq_sprod, Finset.card_product,hd,pow_succ]; exact Nat.mul_le_mul_right _ ih)

theorem mem_avoiding {p w : ℕ} (hp : 10 ≤ p) (hw : Contains p w)
    (start k n : ℕ) (hblock : n / 100 ^ k = start) (hmiss : ¬ Contains n w) :
    n ∈ avoiding p start k := by
  induction k generalizing n with
  | zero => simpa [avoiding] using hblock
  | succ k ih =>
    have hq : n / 100 / 100 ^ k = start := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hblock
    have hhi := ih (n/100) hq (fun h => hmiss (lift_word h))
    have hlo : n % 100 ≠ p := fun he => hmiss (hw.trans (low_pair hp he))
    apply Finset.mem_image.mpr
    exact ⟨(n / 100,n % 100), Finset.mem_product.mpr
      ⟨hhi, Finset.mem_erase.mpr ⟨hlo, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,
      by dsimp; omega⟩

theorem block_bound {p w : ℕ} (hp : 10 ≤ p) (hq : p < 100) (hw : Contains p w)
    (S : Finset ℕ) (start k : ℕ) (hill : ∀ n ∈ S, n / 100 ^ k = start)
    (hm : ∀ n ∈ S, ¬ Contains n w) : S.card ≤ 99 ^ k :=
  (Finset.card_le_card (fun n hn => mem_avoiding hp hw start k n (hill n hn) (hm n hn))).trans
    (avoiding_bound hq start k)

theorem covering_pair {w : ℕ} (hw₀ : 0 < w) (hw₁ : w < 100) :
    ∃ p, 10 ≤ p ∧ p < 100 ∧ Contains p w := by
  by_cases h : 10 ≤ w
  · exact ⟨w, h, hw₁, List.infix_refl _⟩
  · refine ⟨w + 10, by omega, by omega, ?_⟩
    unfold Contains
    rw [Nat.digits_of_lt 10 w (by omega) (by omega),
      Nat.digits_def' (n := w + 10) (by decide) (by omega)]
    have h₁ : (w + 10) % 10 = w := by omega
    exact ⟨[], Nat.digits 10 ((w+10)/10), by simp [h₁]⟩

/-- For any word of one or two decimal digits, bound all missing integers
in an interval made up of B complete blocks of length 100^k. -/
theorem interval_bound {w : ℕ} (hw₀ : 0 < w) (hw₁ : w < 100)
    (S : Finset ℕ) (B k : ℕ) (ht : ∀ n ∈ S, n < B * 100 ^ k)
    (hm : ∀ n ∈ S, ¬ Contains n w) : S.card ≤ B * 99 ^ k := by
  obtain ⟨p, hp, hq, hw⟩ := covering_pair hw₀ hw₁
  have hsub : S ⊆ (Finset.range B).biUnion (fun i => avoiding p i k) := by
    intro n hn
    apply Finset.mem_biUnion.mpr
    refine ⟨n / 100^k, Finset.mem_range.mpr ?_, mem_avoiding hp hw _ k n rfl (hm n hn)⟩
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (ht n hn)
  calc
    S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range B, (avoiding p i k).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range B, 99 ^ k := Finset.sum_le_sum (fun i _ => avoiding_bound hq i k)
    _ = B * 99 ^ k := by simp

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
theorem explicit_ratio : 10000 * 99 ^ 1000 ≤ (100 : ℕ) ^ 1000 := by decide

end CommaBlocks

namespace CommaWindow
open Finset

/-- The first n-1 positive indices omit at most D of the first n-1 positive values. -/
theorem prefix_missing (a : ℕ → ℕ) (n D : ℕ)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < n → a i ≤ i+D) :
    ((Ico 1 n) \ (Ico 1 n).image a).card ≤ D := by
  classical
  let P := Ico 1 n
  have hjP : Set.InjOn a (P : Set ℕ) := by
    intro i hi j hj' h
    exact hj (mem_Ico.mp hi).1 (mem_Ico.mp hj').1 h
  have heq := card_image_of_injOn hjP
  have hsub : P.image a \ P ⊆ Ico n (n+D) := by
    intro x hx
    obtain ⟨himage, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp himage
    obtain ⟨hi₀, hi₁⟩ := mem_Ico.mp hi
    have pos : 1 ≤ a i := hp hi₀
    have bd := hb i hi₀ hi₁
    have low : n ≤ a i := by
      by_contra! h
      exact hnot (mem_Ico.mpr ⟨pos,h⟩)
    exact mem_Ico.mpr ⟨low, by omega⟩
  change (P \ P.image a).card ≤ D
  rw [card_sdiff_comm heq.symm]
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- Either direction of the set difference on a window costs at most 2D. -/
theorem window_errors (a : ℕ → ℕ) (l u D : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < u → a i ≤ i+D) :
    (((Ico l u).image a) \ Ico l u).card ≤ 2*D ∧
      (Ico l u \ (Ico l u).image a).card ≤ 2*D := by
  classical
  let I := Ico l u
  let P := Ico 1 l
  have hpre : (P \ P.image a).card ≤ D :=
    prefix_missing a l D hp hj (fun i hi h => hb i hi (lt_of_lt_of_le h hlu))
  have hsub : I.image a \ I ⊆ (P \ P.image a) ∪ Ico u (u+D) := by
    intro x hx
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hil, hiu⟩ := mem_Ico.mp hi
    have p : 1 ≤ i := hl.trans hil
    have p' : 1 ≤ a i := hp p
    have bound := hb i p hiu
    by_cases h : a i < l
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨p',h⟩,?_⟩
      rintro hh
      obtain ⟨j,hj',he⟩ := mem_image.mp hh
      obtain ⟨hj1,hjl⟩ := mem_Ico.mp hj'
      have same : j=i := hj hj1 p he
      omega
    · apply mem_union_right
      apply mem_Ico.mpr
      exact ⟨by by_contra! hu; exact hn (mem_Ico.mpr ⟨by omega,hu⟩),by omega⟩
  have hbad : (I.image a \ I).card ≤ 2*D := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ico] at hh
    omega
  have hc : (I.image a).card = I.card := card_image_of_injOn (by
    intro i hi j hj' h
    exact hj (hl.trans (mem_Ico.mp hi).1) (hl.trans (mem_Ico.mp hj').1) h)
  exact ⟨hbad, (card_sdiff_comm hc.symm).le.trans hbad⟩

/-- A finite target set in [l,u) loses at most 4D+1 indices when the
next value is also required to lie in the same window. -/
theorem transitions (a : ℕ → ℕ) (l u D : ℕ) (hl : 1 ≤ l) (hlu : l ≤ u)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i < u → a i ≤ i+D)
    (C : Finset ℕ) (hC : C ⊆ Ico l u) :
    C.card ≤ ((Ico l u).filter (fun i => a i ∈ C ∧ a (i+1) ∈ Ico l u)).card + 4*D+1 := by
  classical
  let I := Ico l u
  let G := I.filter (fun i => a i ∈ C ∧ a (i+1) ∈ I)
  let B := I.filter (fun i => i+1 < u ∧ a (i+1) ∉ I)
  obtain ⟨hhigh, hlow⟩ := window_errors a l u D hl hlu hp hj hb
  have hB : B.card ≤ 2*D := by
    refine le_trans (card_le_card_of_injOn (s := B) (t := I.image a \ I)
      (fun i => a (i+1)) ?_ ?_) hhigh
    · intro i hi
      obtain ⟨hI,hu,hn⟩ := mem_filter.mp hi
      have hsucc : i+1 ∈ I := mem_Ico.mpr ⟨by have := (mem_Ico.mp hI).1; omega, hu⟩
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hsucc,hn⟩
    · intro i _ j _ h
      have he : i+1=j+1 := hj (by change 1 ≤ i+1; omega)
        (by change 1 ≤ j+1; omega) h
      omega
  have hcover : C ⊆ ((I \ I.image a) ∪ G.image a) ∪ (B.image a ∪ {a (u-1)}) := by
    intro x hx
    by_cases h : x ∈ I.image a
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      by_cases hg : a (i+1) ∈ I
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx,hg⟩)))
      · apply mem_union_right
        by_cases hu : i+1 < u
        · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu,hg⟩))
        · have he : i = u-1 := by have := (mem_Ico.mp hi).2; omega
          exact mem_union_right _ (mem_singleton.mpr (congrArg a he))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hC hx,h⟩))
  have h := (card_le_card hcover).trans (card_union_le _ _)
  have h₁ := card_union_le (I \ I.image a) (G.image a)
  have h₂ := card_union_le (B.image a) {a (u-1)}
  rw [card_singleton] at h₂
  have h₃ := card_image_le (s := B) (f := a)
  have h₄ := card_image_le (s := G) (f := a)
  change (I \ I.image a).card ≤ 2*D at hlow
  change C.card ≤ G.card + 4*D+1
  omega

/-- In the positive-index convention, the required index is i and its
successor is i+1; i is restricted to the exact half-open window. -/
theorem multiples_window (a : ℕ → ℕ) (h T D : ℕ) (hh : 1 ≤ h) (hh' : h ≤ 9)
    (hT : 10 ∣ T)
    (hp : Set.MapsTo a (Set.Ici 1) (Set.Ici 1)) (hj : Set.InjOn a (Set.Ici 1))
    (hb : ∀ i, 1 ≤ i → i ≤ 10*T → a i ≤ i+D) :
    T/10 - 4*D - 1 ≤
      ((Ico (h*T) ((h+1)*T)).filter
        (fun i => a i % 10 = 0 ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T))).card := by
  classical
  by_cases hzero : T = 0
  · simp [hzero]
  have hl : 1 ≤ h*T := Nat.mul_pos hh (by omega)
  have hlu : h*T ≤ (h+1)*T := Nat.mul_le_mul_right T (by omega)
  have hupper : (h+1)*T ≤ 10*T := Nat.mul_le_mul_right T (by omega)
  let C := (range (T/10)).image (fun j => h*T + 10*j)
  have hC : C ⊆ Ico (h*T) ((h+1)*T) := by
    intro x hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
    have hj₀ := mem_range.mp hj'
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc : C.card = T/10 := by
    change ((range (T/10)).image _).card = _
    rw [card_image_of_injOn (by
      intro i _ j _ he
      change h*T+10*i = h*T+10*j at he
      omega), card_range]
  have hdiv {x : ℕ} (hx : x ∈ C) : x % 10 = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_mul_of_dvd_right hT h) (dvd_mul_right _ _))
  have hcount := transitions a (h*T) ((h+1)*T) D hl hlu hp hj
    (fun i hi hb' => hb i hi (le_of_lt (lt_of_lt_of_le hb' hupper))) C hC
  rw [hc] at hcount
  have hsubset := card_le_card (s := (Ico (h*T) ((h+1)*T)).filter
    (fun i => a i ∈ C ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T)))
    (t := (Ico (h*T) ((h+1)*T)).filter
    (fun i => a i % 10 = 0 ∧ a (i+1) ∈ Ico (h*T) ((h+1)*T))) (by
      intro i hi
      obtain ⟨hm, hc', hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hm,hdiv hc',hs⟩)
  omega

end CommaWindow

namespace CommaBound
open OMA.S_oeis_a369303

def blockLength : ℕ := 100 ^ 1000
def errorSize (m : ℕ) := 100 ^ m * blockLength
def scale (m : ℕ) := 100 * errorSize m

theorem error_pos (m : ℕ) : 0 < errorSize m := by
  unfold errorSize blockLength
  positivity

theorem error_large (m : ℕ) : m + 1 ≤ errorSize m := by
  have small : m + 1 ≤ 100 ^ m := by
    induction m with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have h : 0 < blockLength := by unfold blockLength; positivity
  exact small.trans (Nat.le_mul_of_pos_right _ h)

theorem scale_pow (m : ℕ) : scale m = 10 ^ (2*(m+1001)) := by
  unfold scale errorSize blockLength
  rw [pow_mul, show (10:ℕ)^2=100 by decide]
  calc
    _ = (100 ^ m * 100 ^ 1000) * 100 := Nat.mul_comm _ _
    _ = 100 ^ (m+1000) * 100 := by rw [pow_add (100:ℕ) m 1000]
    _ = 100 ^ ((m+1000)+1) := (pow_succ _ _).symm
    _ = _ := rfl

theorem term_bound (m i : ℕ) (hi : 1 ≤ i) (hicut : i ≤ 10 * scale m) :
    a i ≤ i + errorSize m := by
  classical
  rcases i with _ | _ | _ | k
  · omega
  · have h : a 1 = 1 := CommaPrefix.value_of_prefix (k:=0) (by decide) (by decide)
    change a 1 ≤ 1 + errorSize m
    rw [h]
    omega
  · have h : a 2 = 2 := CommaPrefix.value_of_prefix (k:=0) (by decide) (by decide)
    change a 2 ≤ 2 + errorSize m
    rw [h]
    omega
  · let w := ct (a (k+1)) (a (k+2))
    let E := (Finset.Icc 1 (k+3+errorSize m)).filter (fun x => ¬Contains x w)
    have hw := CommaLeading.ct_bounds (a (k+1)) (CommaCoverage.positive (show 1≤k+2 by omega))
    have es : E.card ≤ errorSize m := by
      apply (CommaBlocks.interval_bound hw.1 hw.2 E (10000*100^m) 1000 ?_ ?_).trans
      · change (10000*100^m)*99^1000 ≤ 100^m*blockLength
        calc
          _ = 100^m*(10000*99^1000) := by rw [mul_comm 10000 (100^m), mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_left _ CommaBlocks.explicit_ratio
      · intro n hn
        have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        change n < (10000*100^m)*blockLength
        rw [mul_assoc]
        change n < 10000*errorSize m
        change k+3 ≤ 10*(100*errorSize m) at hicut
        have := error_pos m
        omega
      · intro n hn
        exact (Finset.mem_filter.mp hn).2
    apply CommaCoverage.value_le_of_few_exceptions k (errorSize m) E es
    intro x hx hx'
    by_cases h : Contains x w
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hx'⟩,h⟩)

end CommaBound

namespace ShannonPermutation
open OMA.S_oeis_a369303 CommaBound

/-- The permutation half of the project's exact conjunction. -/
theorem bijOn : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  classical
  apply CommaCoverage.bijOn_of_many_queries
  intro m hm
  let T := scale m
  let D := errorSize m
  let h := lead m
  have hh := CommaLeading.lead_bounds hm
  have hT : 10 ∣ T := ⟨10*D, by change 100*D=10*(10*D); omega⟩
  let I := Finset.Ico (h*T) ((h+1)*T)
  let good := I.filter (fun i => a i % 10 = 0 ∧ a (i+1) ∈ I)
  have window : T/10 - 4*D - 1 ≤ good.card :=
    CommaWindow.multiples_window a h T D hh.1 hh.2 hT CommaCoverage.positive
      CommaCoverage.injective_on_positive (term_bound m)
  have hD : m+1 ≤ D := error_large m
  have T_eq : T = 100*D := rfl
  have enough : m ≤ good.card := by omega
  have low (i : ℕ) (hi : i ∈ good) : 1 ≤ i := by
    have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have hpos : 0 < h*T := Nat.mul_pos hh.1 (by omega)
    omega
  let S := good.image (fun i => i-1)
  refine ⟨(h+1)*T, S, ?_, ?_⟩
  · have hs : S.card = good.card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj hij
      change i-1 = j-1 at hij
      have := low i hi
      have := low j hj
      omega
    omega
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hiI, hx, hv⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, htop⟩ := Finset.mem_Ico.mp hiI
    have hip := low i hi
    refine ⟨by omega, ?_⟩
    have ht₁ : i-1+1 = i := by omega
    have ht₂ : i-1+2 = i+1 := by omega
    rw [ht₁,ht₂]
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hv
    have ht : T = 10 ^ (2*(m+1001)) := scale_pow m
    change lead m*T ≤ a (i+1) at hlo
    change a (i+1) < (lead m+1)*T at hhi
    rw [ht] at hlo hhi
    exact CommaLeading.contains_ct_of_interval hm hx hlo hhi

end ShannonPermutation

#print axioms ShannonPermutation.bijOn
