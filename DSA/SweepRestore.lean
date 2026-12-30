/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTiny
public import DSA.TimeTree

@[expose] public section

/-!
# Restoring long requests along all paths

Each transition uses only the incoming seats, the current long requests
and the virtual placements supplied for that child. Thus a common path
prefix determines the same assignments at every descendant. Charges
can test individual source labels or the entire extra overflow account.
-/

namespace DSA.Sweep.Seats

open Finset

variable {ι δ : Type} (X : Instance ι)

/-- Long requests removed at one node. -/
structure Layer (S : Finset Seat) (f : ℚ) where
  big : Finset ι
  tiny : Finset ι
  disjoint : Disjoint big tiny
  seat : ι → Seat
  proper : Coloring X big S seat
  bound : ∀ t, ∑ i ∈ active X tiny t, X.height i ≤ f

def changing (A : Finset ι) (V : Finset ℚ) :=
  (touching X A V).filter fun i => ¬covers X V i

def varying (A : Finset ι) (V : Finset ℚ) := Time.width X (changing X A V)

def credit (A : Finset ι) (V : Finset ℚ) (virtual : ι → δ) (w : δ → ℚ) :=
  ∑ i ∈ (touching X A V).filter (covers X V), X.height i * w (virtual i)

theorem split_charge (A : Finset ι) (V : Finset ℚ) (virtual : ι → δ) (o : δ) (w : δ → ℚ) :
    (∑ i ∈ touching X A V, X.height i * w (if covers X V i then virtual i else o)) =
      credit X A V virtual w + varying X A V * w o := by
  rw [credit, varying, changing, Time.width, sum_mul, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : covers X V i <;> simp [h]

variable {X} {S : Finset Seat} {f a : ℚ}

/-- The two kinds of partial intersections charge disjoint requests.
Apply the variation bound of the time partition only once. -/
theorem variation_bound (L : Layer X S f) (V : Finset ℚ) (B : Finset ι) (ha : 0 < a)
    (same : ∀ s ∈ V, ∀ t ∈ V, Time.part X B a s = Time.part X B a t)
    (big : touching X L.big V ⊆ B) (tiny : touching X L.tiny V ⊆ B) :
    varying X L.big V + varying X L.tiny V ≤ a := by
  classical
  have hd : Disjoint (changing X L.big V) (changing X L.tiny V) :=
    L.disjoint.mono ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  rw [varying, varying, Time.width, Time.width, ← sum_union hd]
  refine Time.partial_width X B _ (union_subset ((filter_subset _ _).trans big)
    ((filter_subset _ _).trans tiny)) ha same ?_ ?_
  · intro i hi
    rcases mem_union.mp hi with hi | hi <;> exact (mem_filter.mp (mem_filter.mp hi).1).2
  · intro i hi
    by_contra hn
    have hc : covers X V i := fun t ht => by_contra fun hm => hn ⟨t, ht, hm⟩
    rcases mem_union.mp hi with hi | hi <;> exact (mem_filter.mp hi).2 hc

/-- A transition into a specific nonempty child. -/
structure Edge (X : Instance ι) (δ : Type) (S : Finset Seat) (f a : ℚ) where
  parent : Layer X S f
  V : Finset ℚ
  nonempty : V.Nonempty
  virtual : ι → δ
  variation : varying X parent.big V + varying X parent.tiny V ≤ a

variable [Fintype δ]

structure Reserve (δ : Type) [Fintype δ] (f : ℚ) where
  source : Seat → δ
  shares : δ → ℚ
  total : Stock f shares

def Reserve.score (r : Reserve δ f) (S : Finset Seat) (w : δ → ℚ) :=
  (∑ u ∈ S, u.1 * w (r.source u)) + value r.shares w

def Layer.used (L : Layer X S f) (r : Reserve δ f) (w : δ → ℚ) (t : ℚ) :=
  (∑ i ∈ active X L.big t, X.height i * w (r.source (L.seat i))) +
    tinyUse X L.tiny f r.shares w t

theorem Layer.last (L : Layer X S f) (r : Reserve δ f) (hf : 0 < f)
    (hs : ∀ u ∈ S, 0 ≤ u.1) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) (t : ℚ) :
    L.used r w t ≤ r.score S w :=
  add_le_add (L.proper.active_le hs (fun u => w (r.source u)) (fun _ => hw _) t)
    (r.total.use_le hf L.bound t w hw)

omit [Fintype δ] in
def Edge.provided (e : Edge X δ S f a) (w : δ → ℚ) :=
  credit X e.parent.big e.V e.virtual w + credit X e.parent.tiny e.V e.virtual w

variable [DecidableEq δ]

/-- Where each new source comes from. Above the tiny threshold the
replacement must have exactly the seat height. -/
structure Origin (e : Edge X δ S f a) (o : δ) (r r' : Reserve δ f) : Prop where
  seats : ∀ u, r'.source u = r.source u ∨ r'.source u = o ∨
    ∃ i ∈ e.parent.big, covers X e.V i ∧ X.height i = u.1 ∧ r'.source u = e.virtual i
  tiny : ∀ d, 0 < r'.shares d → 0 < r.shares d ∨ d = o ∨
    ∃ i ∈ e.parent.tiny, covers X e.V i ∧ d = e.virtual i

theorem Edge.transition (e : Edge X δ S f a) (r : Reserve δ f) (o : δ)
    (hf : 0 < f) (hs : ∀ u ∈ S, 0 ≤ u.1) :
    ∃ r' : Reserve δ f, Origin e o r r' ∧ ∀ t ∈ e.V, ∀ w : δ → ℚ, (∀ d, 0 ≤ w d) →
      e.parent.used r w t + r'.score S w ≤ r.score S w + e.provided w + a*w o := by
  obtain ⟨next, hn', hn⟩ := e.parent.proper.child hs e.V r.source e.virtual o
  obtain ⟨z, hz, ht', ht⟩ := r.total.child hf e.parent.bound e.V e.nonempty e.virtual o
  refine ⟨⟨next, z, hz⟩, ⟨hn', ht'⟩, fun t htm w hw => ?_⟩
  have h₁ := hn t htm w hw
  have h₂ := ht t htm w hw
  rw [split_charge] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right e.variation (hw o)
  simp only [Layer.used, Reserve.score, Edge.provided]
  linarith

variable (o : δ) (hf : 0 < f) (hs : ∀ u ∈ S, 0 ≤ u.1)

/-- The next state is chosen before the slot and the charge function. -/
noncomputable def advance (r : Reserve δ f) (e : Edge X δ S f a) : Reserve δ f :=
  (e.transition r o hf hs).choose

noncomputable def enter (r : Reserve δ f) (path : List (Edge X δ S f a)) :=
  path.foldl (advance o hf hs) r

theorem enter_append (r : Reserve δ f) (pre post : List (Edge X δ S f a)) :
    enter o hf hs r (pre ++ post) = enter o hf hs (enter o hf hs r pre) post := by
  simp [enter]

theorem enter_origin (r : Reserve δ f) (path : List (Edge X δ S f a)) :
    (∀ u, (enter o hf hs r path).source u = r.source u ∨
      (enter o hf hs r path).source u = o ∨
      ∃ e ∈ path, ∃ i ∈ e.parent.big, covers X e.V i ∧ X.height i = u.1 ∧
        (enter o hf hs r path).source u = e.virtual i) ∧
    (∀ d, 0 < (enter o hf hs r path).shares d → 0 < r.shares d ∨ d = o ∨
      ∃ e ∈ path, ∃ i ∈ e.parent.tiny, covers X e.V i ∧ d = e.virtual i) := by
  induction path generalizing r with
  | nil => simp [enter]; exact fun _ h => Or.inl h
  | cons e path ih =>
    let r' := advance o hf hs r e
    have hr : Origin e o r r' := (e.transition r o hf hs).choose_spec.1
    obtain ⟨hb, ht⟩ := ih r'
    change (∀ u, (enter o hf hs r' path).source u = r.source u ∨ _) ∧ _
    constructor
    · intro u
      rcases hb u with he | ho | ⟨g, hg, hi⟩
      · rcases hr.seats u with h | h | h
        · exact Or.inl (he.trans h)
        · exact Or.inr (Or.inl (he.trans h))
        · refine Or.inr (Or.inr ⟨e, by simp, ?_⟩)
          obtain ⟨i, hi, hcov, hh, hv⟩ := h
          exact ⟨i, hi, hcov, hh, he.trans hv⟩
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ⟨g, List.mem_cons_of_mem _ hg, hi⟩)
    · intro d hd
      rcases ht d hd with h | h | ⟨g, hg, hi⟩
      · rcases hr.tiny d h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨e, by simp, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨g, List.mem_cons_of_mem _ hg, hi⟩)

noncomputable def served (w : δ → ℚ) (t : ℚ) (last : Layer X S f) :
    Reserve δ f → List (Edge X δ S f a) → ℚ
  | r, [] => last.used r w t
  | r, e :: path => e.parent.used r w t + served w t last (advance o hf hs r e) path

theorem path_bound (r : Reserve δ f) (path : List (Edge X δ S f a)) (last : Layer X S f)
    (t : ℚ) (ht : ∀ e ∈ path, t ∈ e.V) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    served o hf hs w t last r path ≤
      r.score S w + (path.map fun e => e.provided w).sum + path.length * a * w o := by
  induction path generalizing r with
  | nil => simpa [served] using last.last r hf hs w hw t
  | cons e path ih =>
    have step : e.parent.used r w t + (advance o hf hs r e).score S w ≤
        r.score S w + e.provided w + a*w o :=
      (e.transition r o hf hs).choose_spec.2 t (ht e (by simp)) w hw
    have rest := ih (advance o hf hs r e) (fun d hd => ht d (List.mem_cons_of_mem _ hd))
    rw [served, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith

def root : Reserve δ f := ⟨fun _ => o, fun d => if d = o then f else 0, Stock.root hf.le o⟩

theorem root_score {H : Finset ℚ} (hp : ∀ h ∈ H, 0 < h) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    (root o hf).score (seats H f) w ≤ ((H.card + 1 : ℚ)*f) * w o := by
  have he : value (fun d => if d = o then f else 0) w = f * w o := by
    simp [value, ite_mul]
  simp only [root, Reserve.score, he]
  simpa only [add_mul, sum_mul] using mul_le_mul_of_nonneg_right (root_width hp hf.le) (hw o)

/-- Total restoration charge, with at most p-1 transitions. For an
ordinary source indicator the extra term vanishes. For the overflow
indicator it is precisely the separate restoration budget. -/
theorem restore {H : Finset ℚ} (hp : ∀ h ∈ H, 0 < h)
    (path : List (Edge X δ (seats H f) f a)) (last : Layer X (seats H f) f)
    {k p : ℕ} (hk : H.card ≤ k) (hlen : path.length ≤ p-1) (ha : 0 ≤ a)
    (t : ℚ) (ht : ∀ e ∈ path, t ∈ e.V) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    served o hf (fun _ hu => (hp _ (mem_seats.mp hu).1).le) w t last (root o hf) path ≤
      (path.map fun e => e.provided w).sum + (((k:ℚ)+1)*f + ((p-1:ℕ):ℚ)*a)*w o := by
  refine (path_bound o hf (fun _ hu => (hp _ (mem_seats.mp hu).1).le)
    (root o hf) path last t ht w hw).trans ?_
  have hb := root_score o hf hp w hw
  have hc : ((H.card:ℚ)+1)*f*w o ≤ ((k:ℚ)+1)*f*w o :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_left (by exact_mod_cast hk) _) hf.le) (hw o)
  have he : (path.length:ℚ)*a*w o ≤ ((p-1:ℕ):ℚ)*a*w o :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) ha) (hw o)
  linarith

end DSA.Sweep.Seats
