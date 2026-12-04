import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MO124631

abbrev Job (q : ℕ) := Fin (3 * q) ⊕ (Fin q ⊕ Fin q)
abbrev Slot (n : ℕ) := Fin n × Bool

def small {q : ℕ} (i : Fin q) : Job q := .inr (.inl i)
def anchor {q : ℕ} (i : Fin q) : Job q := .inr (.inr i)

def tag {q : ℕ} (i : Fin q) : ℕ := q + (i.val + 1)
def scale (q : ℕ) : ℕ := (∑ i : Fin q, tag i) + 1
def cap (q B : ℕ) : ℕ := scale q * B + 2 * q
def limit (q B : ℕ) : ℕ := ∑ i : Fin q, (scale q * B + tag i)

def weight {q : ℕ} (a : Fin (3 * q) → ℕ) (B : ℕ) : Job q → ℕ
  | .inl j => scale q * a j
  | .inr (.inl i) => tag i
  | .inr (.inr i) => scale q * B + tag i

def atSlot {J P : Type*} [Fintype J] [DecidableEq P]
    (w : J → ℕ) (place : J → P) (p : P) : ℕ :=
  ∑ j, if place j = p then w j else 0

def duration {q n : ℕ} (a : Fin (3 * q) → ℕ) (B : ℕ) (s : Job q → Slot n)
    (r : Fin n) : ℕ :=
  max (atSlot (weight a B) s (r, false)) (atSlot (weight a B) s (r, true))

def other {n : ℕ} (p : Slot n) : Slot n := (p.1, !p.2)

theorem sum_atSlot {J P : Type*} [Fintype J] [Fintype P] [DecidableEq P]
    (w : J → ℕ) (s : J → P) : ∑ p, atSlot w s p = ∑ j, w j := by
  classical
  unfold atSlot
  rw [Finset.sum_comm]
  simp

theorem weight_le_atSlot {J P : Type*} [Fintype J] [DecidableEq P]
    (w : J → ℕ) (s : J → P) (j : J) : w j ≤ atSlot w s (s j) := by
  classical
  unfold atSlot
  have h := Finset.single_le_sum (f := fun k => if s k = s j then w k else 0)
    (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa using h

theorem two_weights_le {J P : Type*} [Fintype J] [DecidableEq P]
    (w : J → ℕ) (s : J → P) {j k : J} (hjk : j ≠ k) (hs : s j = s k) :
    w j + w k ≤ atSlot w s (s j) := by
  classical
  let f : J → ℕ := fun t => if s t = s j then w t else 0
  have hsum : ∑ t ∈ ({j, k} : Finset J), f t = w j + w k := by
    simp [f, hjk, hs]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem tag_bounds {q : ℕ} (i : Fin q) : q + 1 ≤ tag i ∧ tag i ≤ 2 * q := by
  unfold tag
  have := i.isLt
  omega

theorem tag_lt_scale {q : ℕ} (i : Fin q) : tag i < scale q := by
  unfold scale
  exact Nat.lt_succ_of_le (Finset.single_le_sum (fun j _ => Nat.zero_le (tag j))
    (Finset.mem_univ i))

theorem tag_injective (q : ℕ) : Function.Injective (@tag q) := by
  intro i j h
  apply Fin.ext
  unfold tag at h
  omega

theorem size_bounds (q B : ℕ) :
    Fintype.card (Job q) = 5 * q ∧
    cap q B ≤ (2 * q * q + 1) * B + 2 * q ∧ limit q B ≤ q * cap q B := by
  have hs : scale q ≤ 2 * q * q + 1 := by
    have hsum : (∑ i : Fin q, tag i) ≤ 2 * q * q := calc
      _ ≤ ∑ _i : Fin q, 2 * q := Finset.sum_le_sum (fun i _ => (tag_bounds i).2)
      _ = _ := by simp [mul_comm]
    unfold scale
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp [Job]
    omega
  · unfold cap
    exact Nat.add_le_add_right (Nat.mul_le_mul_right B hs) _
  · unfold limit
    calc
      _ ≤ ∑ _i : Fin q, cap q B := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.add_le_add_left (tag_bounds i).2 _
      _ = _ := by simp

theorem sum_weight {q B : ℕ} {a : Fin (3 * q) → ℕ}
    (hs : ∑ j, a j = q * B) : ∑ j, weight a B j = 2 * limit q B := by
  unfold limit
  simp only [Fintype.sum_sum_type, weight, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, hs]
  ring

theorem load_split {q n B : ℕ} (a : Fin (3 * q) → ℕ) (s : Job q → Slot n)
    (p : Slot n) :
    atSlot (weight a B) s p =
      scale q * atSlot a (fun j => s (.inl j)) p + atSlot tag (fun i => s (small i)) p +
      atSlot (fun i => scale q * B + tag i) (fun i => s (anchor i)) p := by
  unfold atSlot
  simp only [Fintype.sum_sum_type, weight, small, anchor, Finset.mul_sum]
  rw [← add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

theorem all_balanced {q n B : ℕ} {a : Fin (3 * q) → ℕ} {s : Job q → Slot n}
    (hs : ∑ j, a j = q * B) (ht : ∑ r, duration a B s r ≤ limit q B) :
    ∀ r : Fin n, atSlot (weight a B) s (r, false) = atSlot (weight a B) s (r, true) := by
  classical
  let L := atSlot (weight a B) s
  have htotal : ∑ r : Fin n, (L (r, false) + L (r, true)) = 2 * limit q B := by
    rw [← sum_weight hs, ← sum_atSlot (weight a B) s, Fintype.sum_prod_type]
    simp [L, add_comm]
  let slack (r : Fin n) := 2 * duration a B s r - (L (r, false) + L (r, true))
  have heq (r : Fin n) : L (r, false) + L (r, true) + slack r = 2 * duration a B s r := by
    dsimp [slack, duration, L]
    omega
  have hzero : ∑ r, slack r = 0 := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (r : Fin n) _ => heq r)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal] at he
    omega
  intro r
  have hr := Finset.single_le_sum (f := slack) (fun j _ => Nat.zero_le _) (Finset.mem_univ r)
  have hsr : slack r = 0 := by omega
  have h := heq r
  rw [hsr, Nat.add_zero] at h
  have hd : duration a B s r = max (L (r, false)) (L (r, true)) := rfl
  change L (r, false) = L (r, true)
  rcases le_total (L (r, false)) (L (r, true)) with hle | hle
  · rw [max_eq_right hle] at hd
    omega
  · rw [max_eq_left hle] at hd
    omega

theorem scaled_and_remainder {M B v u r : ℕ}
    (hv : v < M) (hr : r < M) (h : M * u + v = M * B + r) : u = B ∧ v = r := by
  have heq := congrArg (fun t : ℕ => t % M) h
  simp [Nat.add_mod, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hr] at heq
  have hMul : M * u = M * B := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) hMul, heq⟩

theorem eq_or_other {n : ℕ} {p t : Slot n} (h : p.1 = t.1) : p = t ∨ p = other t := by
  obtain ⟨r, b⟩ := p
  obtain ⟨s, c⟩ := t
  change r = s at h
  subst s
  cases b <;> cases c <;> simp [other]

-- 在工作量下界处，每轮必须平衡。长任务独占一个队列，且工时互异，所以不能同轮。
theorem recover_groups {q n B : ℕ} {a : Fin (3 * q) → ℕ} {s : Job q → Slot n}
    (ha : ∀ j, 0 < a j) (hs : ∑ j, a j = q * B)
    (hc : ∀ p, atSlot (weight a B) s p ≤ cap q B)
    (ht : ∑ r, duration a B s r ≤ limit q B) :
    ∃ g : Fin (3 * q) → Fin q, ∀ i, atSlot a g i = B := by
  classical
  let L := atSlot (weight a B) s
  let round (i : Fin q) := (s (anchor i)).1
  have hbal := all_balanced hs ht
  have hflip (p : Slot n) : L (other p) = L p := by
    obtain ⟨r, b⟩ := p
    cases b
    · exact (hbal r).symm
    · exact hbal r
  have hbig (i : Fin q) (j : Job q) : q + 1 ≤ weight a B j := by
    rcases j with j | (k | k)
    · have hmul := Nat.mul_le_mul_left (scale q) (show 1 ≤ a j by exact ha j)
      simp only [Nat.mul_one] at hmul
      have hb := (tag_bounds i).1
      have hsc := tag_lt_scale i
      change q + 1 ≤ scale q * a j
      omega
    · exact (tag_bounds k).1
    · have h := (tag_bounds k).1
      change q + 1 ≤ scale q * B + tag k
      omega
  have hexclusive (i : Fin q) (j : Job q) (hj : j ≠ anchor i) : s j ≠ s (anchor i) := by
    intro hp
    have hpair := two_weights_le (weight a B) s (Ne.symm hj) hp.symm
    have hcap : L (s (anchor i)) ≤ scale q * B + 2 * q := hc _
    have hi := (tag_bounds i).1
    have hj' := hbig i j
    change (scale q * B + tag i) + weight a B j ≤ L (s (anchor i)) at hpair
    omega
  have hanchor (i : Fin q) : L (s (anchor i)) = scale q * B + tag i := by
    unfold L atSlot
    rw [Finset.sum_eq_single (anchor i)]
    · simp [anchor, weight]
    · intro j _ hj
      simp [hexclusive i j hj]
    · simp
  have hinj : Function.Injective round := by
    intro i j hij
    have hloads : L (s (anchor i)) = L (s (anchor j)) := by
      rcases eq_or_other hij with h | h
      · rw [h]
      · rw [h, hflip]
    rw [hanchor, hanchor] at hloads
    exact tag_injective q (by omega)
  have hother_ne (p : Slot n) : p ≠ other p := by
    obtain ⟨r, b⟩ := p
    cases b <;> simp [other]
  have hordinary (i : Fin q) : atSlot a (fun j => s (.inl j)) (other (s (anchor i))) = B := by
    let p := other (s (anchor i))
    have hpartner : L p = scale q * B + tag i := (hflip _).trans (hanchor i)
    have hnone : atSlot (fun k => scale q * B + tag k) (fun k => s (anchor k)) p = 0 := by
      unfold atSlot
      apply Finset.sum_eq_zero
      intro k _
      have hk : s (anchor k) ≠ p := by
        intro he
        have hfst := congrArg (fun t : Slot n => t.1) he
        have hi : round k = round i := hfst
        have hki := hinj hi
        subst k
        exact hother_ne _ he
      simp [hk]
    have htags : atSlot tag (fun k => s (small k)) p < scale q := by
      unfold atSlot scale
      apply Nat.lt_succ_of_le
      apply Finset.sum_le_sum
      intro k _
      split <;> omega
    change atSlot a (fun j => s (.inl j)) p = B
    have hload := load_split (B := B) a s p
    change L p = _ at hload
    rw [hnone, add_zero, hpartner] at hload
    exact (scaled_and_remainder htags (tag_lt_scale i) hload.symm).1
  have hd_anchor (i : Fin q) : duration a B s (round i) = scale q * B + tag i := by
    have h := hanchor i
    change atSlot (weight a B) s (s (anchor i)) = _ at h
    cases hslot : s (anchor i) with
    | mk r b => cases b <;> simpa [round, hslot, duration, hbal r] using h
  let used := Finset.univ.image round
  have hsum_used : ∑ r ∈ used, duration a B s r = limit q B := by
    unfold used
    rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    exact Finset.sum_congr rfl (fun i _ => hd_anchor i)
  have hcover (j : Fin (3 * q)) : ∃ i, round i = (s (.inl j)).1 := by
    by_contra! hn
    let r := (s (.inl j)).1
    have hnot : r ∉ used := by
      simp only [used, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hn
    have hu := Finset.sum_le_sum_of_subset (f := duration a B s)
      (Finset.subset_univ (insert r used))
    rw [Finset.sum_insert hnot, hsum_used] at hu
    have hl := weight_le_atSlot (weight a B) s (.inl j)
    have hpos : 0 < weight a B (.inl j) := Nat.mul_pos (by simp [scale]) (ha j)
    have hupper : L (s (.inl j)) ≤ duration a B s r := by
      change L (s (.inl j)) ≤ max (L (r, false)) (L (r, true))
      cases he : s (.inl j) with
      | mk u b =>
          cases b
          · simp only [r, he]
            exact le_max_left _ _
          · simp only [r, he]
            exact le_max_right _ _
    change weight a B (.inl j) ≤ L (s (.inl j)) at hl
    omega
  let g (j : Fin (3 * q)) := Classical.choose (hcover j)
  have hg (j : Fin (3 * q)) : round (g j) = (s (.inl j)).1 := Classical.choose_spec (hcover j)
  have he (j : Fin (3 * q)) (i : Fin q) :
      g j = i ↔ s (.inl j) = other (s (anchor i)) := by
    constructor
    · intro hi
      have hround := hg j
      rw [hi] at hround
      rcases eq_or_other hround.symm with hh | hh
      · exact (hexclusive i (.inl j) (by simp [anchor]) hh).elim
      · exact hh
    · intro hh
      apply hinj
      have hfst := congrArg (fun t : Slot n => t.1) hh
      exact (hg j).trans hfst
  exact ⟨g, fun i => by simpa only [atSlot, he] using hordinary i⟩

theorem schedule_groups {q B : ℕ} {a : Fin (3 * q) → ℕ}
    (g : Fin (3 * q) → Fin q) (hg : ∀ i, atSlot a g i = B) :
    ∃ s : Job q → Slot q, (∀ p, atSlot (weight a B) s p ≤ cap q B) ∧
      (∑ r, duration a B s r ≤ limit q B) := by
  classical
  let s : Job q → Slot q := fun
    | .inl j => (g j, false)
    | .inr (.inl i) => (i, false)
    | .inr (.inr i) => (i, true)
  have hfalse (i : Fin q) : atSlot (weight a B) s (i, false) = scale q * B + tag i := by
    rw [load_split]
    have hi := hg i
    simp only [atSlot] at hi
    simp [atSlot, s, small, anchor, hi]
  have htrue (i : Fin q) : atSlot (weight a B) s (i, true) = scale q * B + tag i := by
    rw [load_split]
    simp [atSlot, s, small, anchor]
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨i, b⟩
    have h := Nat.add_le_add_left (tag_bounds i).2 (scale q * B)
    cases b
    · simpa [cap, hfalse] using h
    · simpa [cap, htrue] using h
  · simp [duration, hfalse, htrue, limit]

-- 此等价性允许任意有限轮数，且右侧的每个原任务只分配一次。
theorem reduction_iff {q B : ℕ} {a : Fin (3 * q) → ℕ}
    (ha : ∀ j, 0 < a j) (hs : ∑ j, a j = q * B) :
    (∃ (n : ℕ) (s : Job q → Slot n),
        (∀ p, atSlot (weight a B) s p ≤ cap q B) ∧ (∑ r, duration a B s r ≤ limit q B)) ↔
      ∃ g : Fin (3 * q) → Fin q, ∀ i, atSlot a g i = B := by
  constructor
  · rintro ⟨_, s, hc, ht⟩
    exact recover_groups (s := s) ha hs hc ht
  · rintro ⟨g, hg⟩
    obtain ⟨s, hc, ht⟩ := schedule_groups g hg
    exact ⟨q, s, hc, ht⟩

theorem group_card {q B : ℕ} {a : Fin (3 * q) → ℕ} (hB : 0 < B)
    (hlo : ∀ j, B < 4 * a j) (hhi : ∀ j, 2 * a j < B)
    (g : Fin (3 * q) → Fin q) (i : Fin q) (h : atSlot a g i = B) :
    (Finset.univ.filter (fun j => g j = i)).card = 3 := by
  let block := Finset.univ.filter (fun j => g j = i)
  have hsum : ∑ j ∈ block, a j = B := by
    simpa only [block, Finset.sum_filter, atSlot] using h
  have hl : block.card * (B + 1) ≤ 4 * B := calc
    _ = ∑ _j ∈ block, (B + 1) := by simp
    _ ≤ ∑ j ∈ block, 4 * a j := Finset.sum_le_sum (fun j _ => by have := hlo j; omega)
    _ = _ := by rw [← Finset.mul_sum, hsum]
  have hu : 2 * B ≤ block.card * (B - 1) := calc
    _ = ∑ j ∈ block, 2 * a j := by rw [← Finset.mul_sum, hsum]
    _ ≤ ∑ _j ∈ block, (B - 1) := Finset.sum_le_sum (fun j _ => by have := hhi j; omega)
    _ = _ := by simp
  have hle : block.card ≤ 3 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right (B + 1) (show 4 ≤ block.card by omega)
    omega
  have hge : 3 ≤ block.card := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right (B - 1) (show block.card ≤ 2 by omega)
    omega
  change block.card = 3
  omega

theorem three_partition_reduction {q B : ℕ} {a : Fin (3 * q) → ℕ} (hB : 0 < B)
    (hlo : ∀ j, B < 4 * a j) (hhi : ∀ j, 2 * a j < B) (hs : ∑ j, a j = q * B) :
    (∃ (n : ℕ) (s : Job q → Slot n),
        (∀ p, atSlot (weight a B) s p ≤ cap q B) ∧ (∑ r, duration a B s r ≤ limit q B)) ↔
      ∃ g : Fin (3 * q) → Fin q, ∀ i, atSlot a g i = B ∧
        (Finset.univ.filter (fun j => g j = i)).card = 3 := by
  have ha (j : Fin (3 * q)) : 0 < a j := by have := hlo j; omega
  rw [reduction_iff ha hs]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i => ⟨hg i, group_card hB hlo hhi g i (hg i)⟩⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i => (hg i).1⟩

end MO124631
