/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestSeat
public import DSA.Hardness.TwoBisectLayout

@[expose] public section

/-!
## Repeating the three-height test instructions

Each duplicate rank reads the bits of its original rank. The placement
proof may process the copies in separate steps. When they are processed
simultaneously, every synchronization required by the placement still
holds, since each ordinary step changes only one role.
-/

namespace DSA.Hardness

namespace Calendar

variable {r w : ℕ} {C D : Calendar r}

/-- A change of timing that preserves all simultaneous replacements
and all checkpoint heights preserves a seating. -/
def Seating.retime (s : C.Seating w) (last : D.last = C.last)
    (same : ∀ n a, D.replace n a = C.replace n a)
    (height : ∀ n a x, D.height n a x = C.height n a x)
    (delay : ∀ n a x y, C.delay n a x = C.delay n a y → D.delay n a x = D.delay n a y)
    (single : ∀ n, n+1 ≤ D.last → D.span (n+1) = 1 ∨ ∃! a, D.replace (n+1) a = true) :
    D.Seating w := by
  have ht (n : ℕ) (hn : n ≤ D.last) (a : Fin 4) (x : Fin r) :
      D.tape.height (D.current n a x) = C.tape.height (C.current n a x) := by
    induction n with
    | zero => exact height 0 a x
    | succ n ih =>
      cases h : D.replace (n+1) a with
      | false =>
        rw [D.current_stay n a x h,C.current_stay n a x ((same _ _).symm.trans h)]
        exact ih (by omega)
      | true =>
        simp only [tape, role_current, rank_current, D.current_eq _ hn _ _ h,
          C.current_eq _ (hn.trans_eq last) _ _ ((same _ _).symm.trans h)]
        exact height _ _ _
  refine ⟨s.home,s.offset,?_,?_,single,?_,?_⟩
  · intro n hn a ha
    exact s.stay n (hn.trans_eq last) a ((same _ _).symm.trans ha)
  · intro n hn a x y e
    exact delay _ _ _ _ (s.synchronous n (hn.trans_eq last) a x y e)
  · intro n hn a x
    rw [ht n hn]
    exact s.inside n (hn.trans_eq last) a x
  · intro n hn a b ne x y e
    rw [ht n hn, ht n hn]
    exact s.apart n (hn.trans_eq last) a b ne x y e

end Calendar

namespace Tests.Copies

variable {m r q Q U : ℕ} (f : Fin r → Fin m)

def bit (b : Bit m) : Bit r := ⟨b.value ∘ f,b.index⟩

def mode : Mode m → Mode r
  | .lower b => .lower (bit f b)
  | .raise b => .raise (bit f b)
  | .normal => .normal
  | .change => .change

def step (s : Act m) : Act r := ⟨s.role,mode f s.mode⟩

theorem step_height (s : Act m) (x : Fin r) :
    (step f s).height U x = s.height U (f x) := by
  rcases s with ⟨a,b⟩
  cases b <;> rfl

theorem step_delay (cls : ∀ x, x.val < Q ↔ (f x).val < q)
    (s : Act m) (x y : Fin r) (h : (step f s).delay Q x = (step f s).delay Q y) :
    s.delay q (f x) = s.delay q (f y) := by
  have ordinary_inj (a : Fin 4) (e : ordinary a x = ordinary a y) : x = y := by
    unfold ordinary at e
    split at e <;> omega
  rcases s with ⟨a,b⟩
  cases b with
  | change =>
    simpa only [step, mode, Act.delay, shift, Ranks.classCode, cls] using h
  | lower b | raise b | normal =>
    rw [ordinary_inj a h]

theorem act_map (l : Code m) (i : ℕ) :
    action (l.map (step f)) i = step f (action l i) := by
  simp only [action, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The retimed seating keeps the explicit room and offset of every rank. -/
def repeatSeat (l : Code m) (hm : 0 < m) (hr : 0 < r) (hu : 6 ≤ U)
    (cls : ∀ x, x.val < Q ↔ (f x).val < q)
    (s : (compile (l.map (step f)) Q U hr hu).Seating (4*U)) :
    ((compile l q U hm hu).byRank f).Seating (4*U) := by
  let C := compile l q U hm hu
  let D := C.byRank f
  change D.Seating (4*U)
  refine s.retime ?_ ?_ ?_ ?_ ?_
  · simp [D,C,Calendar.byRank]
  · intro n a
    simp [D,C,Calendar.byRank,compile,act_map,step]
  · intro n a x
    simp [D,C,Calendar.byRank,compile,act_map,step_height]
  · intro n a x y
    simp only [D,C,Calendar.byRank,compile,act_map]
    split
    · exact fun _ => rfl
    · exact step_delay f cls _ x y
  · intro n hn
    by_cases h : n+1 < 8
    · exact .inl (by simp [D,C,Calendar.byRank,compile,h])
    · exact .inr ((compile_prepared l q U hm hu).single _ (by omega) hn)

theorem repeated (l : Code m) (hm : 0 < m) (hr : 0 < r) (hu : 6 ≤ U)
    (cls : ∀ x, x.val < Q ↔ (f x).val < q)
    (s : (compile (l.map (step f)) Q U hr hu).Seating (4*U)) :
    Nonempty (((compile l q U hm hu).byRank f).tape.Layout r (4*U)) := by
  exact ⟨(repeatSeat f l hm hr hu cls s).layout⟩

end Tests.Copies
end DSA.Hardness
