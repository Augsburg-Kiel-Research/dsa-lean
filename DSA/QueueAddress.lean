/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueOutput

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The maximum top of the supplied packing is measured from the tape.
No estimate on the optimum occurs in the decoding algorithm. -/

def location (q : Task) (ys : List ℚ) (o : Out) := ys.getD ((build q).idxOf o) 0

def base (q : Task) (ys : List ℚ) :=
  ((build q).map fun o => location q ys o + size (job o)).foldl max 0

def extra (q : Task) (ys : List ℚ) (a : ℚ) (k : ℕ) :=
  base q ys + preceding q a + k * a

def address (q : Task) (ys : List ℚ) (i : Item) :=
  let t := pick q i
  if t.1.isEmpty then extra q ys (size i) t.2
  else location q ys (t.1.headD (i,i,0,0,0,0))

def recover (q : Task) (ys : List ℚ) := (data q).map (address q ys)

variable {q : Task} {i j : Item} {o : Out} {a b : ℚ} {k l : ℕ} {ys : List ℚ}

theorem location_index (y : Index q → ℚ) (ho : o ∈ build q) :
    location q (List.ofFn y) o = y (index ho) := by
  simp [location,List.getD_eq_getElem?_getD,
    List.idxOf_lt_length_iff.mpr ho,index]

theorem base_nonneg (q : Task) (ys : List ℚ) : 0 ≤ base q ys :=
  ((fold_max_le _ _ _).mp (show base q ys ≤ base q ys from le_rfl)).1

theorem base_upper (ys : List ℚ) (ho : o ∈ build q) :
    location q ys o + size (job o) ≤ base q ys :=
  ((fold_max_le _ _ _).mp (show base q ys ≤ base q ys from le_rfl)).2 _
    (List.mem_map_of_mem ho)

theorem Ready.base_le (h : Ready q) {y : Index q → ℚ} {C : ℝ}
    (hy : h.output.Fits (fun u => (y u : ℝ)) C) : (base q (List.ofFn y) : ℝ) ≤ C := by
  rcases max_mem ((build q).map fun o => location q (List.ofFn y) o + size (job o)) 0 with he | he
  · change base q (List.ofFn y) = 0 at he
    rw [he,Rat.cast_zero]
    exact hy.nonneg
  obtain ⟨o,ho,he⟩ := List.mem_map.mp he
  change location _ _ _ + size _ = base q (List.ofFn y) at he
  rw [← he,location_index y ho,Rat.cast_add]
  have hu := hy.top (index ho)
  change (y (index ho) : ℝ) + (size (job (record q (index ho))) : ℝ) ≤ C at hu
  rw [record_index] at hu
  exact hu

theorem extra_le (ys : List ℚ) (ha : 0 < a) (hk : k < capacity (plan q a) (steps q)) :
    extra q ys a k + a ≤ base q ys + (preceding q a + cost q a) := by
  have hh : (k : ℚ) + 1 ≤ capacity (plan q a) (steps q) := by exact_mod_cast hk
  unfold cost extra
  linarith [mul_le_mul_of_nonneg_right hh ha.le]

theorem extra_lower (h : Ready q) (ys : List ℚ) (ha : a ∈ classes q) (k : ℕ) :
    base q ys + preceding q a ≤ extra q ys a k :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.pos _ ha).le)

theorem extra_base (h : Ready q) (ys : List ℚ) (ha : a ∈ classes q) (k : ℕ) :
    base q ys ≤ extra q ys a k :=
  (le_add_of_nonneg_right (h.preceding_nonneg _)).trans (extra_lower h ys ha k)

theorem extra_sep (h : Ready q) (ys : List ℚ) (ha : a ∈ classes q) (hb : b ∈ classes q)
    (hk : k < capacity (plan q a) (steps q)) (hl : l < capacity (plan q b) (steps q))
    (hne : a = b → k ≠ l) :
    extra q ys a k + a ≤ extra q ys b l ∨ extra q ys b l + b ≤ extra q ys a k := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact .inl ((extra_le ys (h.pos _ ha) hk).trans ((add_le_add_right
      (h.preceding_mono ha hab) _).trans (extra_lower h ys hb l)))
  · rcases (hne rfl).lt_or_gt with he | he
    · have he' : (k : ℚ) + 1 ≤ l := by exact_mod_cast he
      left
      unfold extra
      linarith [mul_le_mul_of_nonneg_right he' (h.pos _ ha).le]
    have he' : (l : ℚ) + 1 ≤ k := by exact_mod_cast he
    right
    unfold extra
    linarith [mul_le_mul_of_nonneg_right he' (h.pos _ ha).le]
  exact .inr ((extra_le ys (h.pos _ hb) hl).trans ((add_le_add_right
    (h.preceding_mono hb hba) _).trans (extra_lower h ys ha k)))

theorem by_output (ys : List ℚ) (he : pick q i = redeem o) :
    address q ys i = location q ys o := by simp [address,he,redeem]

theorem by_strip (ys : List ℚ) (he : pick q i = seat k) :
    address q ys i = extra q ys (size i) k := by simp [address,he,seat]

variable {y : Index q → ℚ} {C : ℝ}

theorem Ready.address_bounds (h : Ready q) (hy : h.output.Fits (fun u => (y u : ℝ)) C)
    (hi : i ∈ data q) : 0 ≤ address q (List.ofFn y) i ∧
    address q (List.ofFn y) i + size i ≤ base q (List.ofFn y) + total q := by
  rcases h.valid hi with ⟨o,ho,he,_,hh⟩ | ⟨k,hk,he⟩
  · rw [by_output _ he]
    constructor
    · rw [location_index _ ho]
      exact_mod_cast hy.bottom _
    rw [← hh]
    exact (base_upper _ ho).trans (le_add_of_nonneg_right h.total_nonneg)
  rw [by_strip _ he]
  exact ⟨(base_nonneg _ _).trans (extra_base h _ (class_mem hi) _),
    (extra_le _ (h.pos _ (class_mem hi)) hk).trans
      (add_le_add_right (h.preceding_total (class_mem hi)) _)⟩

theorem Ready.address_sep (h : Ready q) (hy : h.output.Fits (fun u => (y u : ℝ)) C)
    (hi : i ∈ data q) (hj : j ∈ data q) (hn : i ≠ j) (ht : Touch i j) :
    address q (List.ofFn y) i + size i ≤ address q (List.ofFn y) j ∨
    address q (List.ofFn y) j + size j ≤ address q (List.ofFn y) i := by
  rcases h.valid hi with ⟨o,ho,he,hc,hh⟩ | ⟨k,hk,he⟩ <;>
    rcases h.valid hj with ⟨v,hv,hf,hd,hg⟩ | ⟨l,hl,hf⟩
  · have hn' : index ho ≠ index hv := by
      intro hu
      have hw : o = v := (record_index ho).symm.trans
        ((congrArg (record q) hu).trans (record_index hv))
      subst v
      exact hn (h.inj hi hj ht (hh.symm.trans hg) (he.trans hf.symm))
    have ht' : h.output.Meet (index ho) (index hv) := by
      change Touch (job (record q (index ho))) (job (record q (index hv)))
      rw [record_index,record_index]
      exact ⟨hc.1.trans_lt (ht.1.trans_le hd.2),hd.1.trans_lt (ht.2.trans_le hc.2)⟩
    have hu := hy.sep _ _ hn' ht'
    have h₁ : h.output.height (index ho) = size i := (congrArg (size ∘ job) (record_index ho)).trans hh
    have h₂ : h.output.height (index hv) = size j := (congrArg (size ∘ job) (record_index hv)).trans hg
    rw [h₁,h₂] at hu
    rw [by_output _ he,by_output _ hf,location_index _ ho,location_index _ hv]
    exact_mod_cast hu
  · rw [by_output _ he,by_strip _ hf,← hh]
    exact .inl ((base_upper _ ho).trans (extra_base h _ (class_mem hj) _))
  · rw [by_strip _ he,by_output _ hf,← hg]
    exact .inr ((base_upper _ hv).trans (extra_base h _ (class_mem hi) _))
  rw [by_strip _ he,by_strip _ hf]
  exact extra_sep h _ (class_mem hi) (class_mem hj) hk hl (fun hh hu =>
    hn (h.inj hi hj ht hh (he.trans ((congrArg seat hu).trans hf.symm))))

end DSA.Queue.Global
