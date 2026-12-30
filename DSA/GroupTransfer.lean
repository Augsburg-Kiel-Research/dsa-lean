/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupOldRoutes

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {F G : ℕ → ℕ} {P Q : ℕ → Prop} {A D H : E}

/-- A linear scan into arbitrary pairwise distinct cells. The source
and destination expressions may include indirect addresses. -/
def moved (F : ℕ → ℕ) (k j : ℕ) := j = 51 ∨ ∃ i < k, j = F i

def transfer (H A D : E) := scan 51 H (set A D)

structure Transferred (m : Mem) (F G : ℕ → ℕ) (k : ℕ) (n : Mem) : Prop where
  area : Area (moved F k) m n
  exact : ∀ i < k, n (F i) = G i

theorem transfer_spec (B : ℕ) (I : Words) (F G : ℕ → ℕ)
    (hi : Function.Injective F) (ha : ∀ i, F i ≠ 51)
    (hk : k ≤ B) (hg : ∀ i < k, G i ≤ B)
    (bound : ∀ u, Area (moved F k) m u → Term B I u H k)
    (body : ∀ u, Area (moved F k) m u → ∀ i < k, u 51 = i →
        Term B I u A (F i) ∧ Term B I u D (G i))
    (fh : Fit H := by decide) (fa : Fit A := by decide) (fd : Fit D := by decide) :
    ∃ n, Runs B I (transfer H A D) m n (3*k+2) ∧ Transferred m F G k n := by
  let R (i : ℕ) (u : Mem) := u 51 = i ∧ Area (moved F k) m u ∧ ∀ j < i, u (F j) = G j
  have init : R 0 (write m 51 0) :=
    ⟨write_eq ..,(Area.refl _ m).set _ (Or.inl rfl),by simp⟩
  have step (i : ℕ) (hil : i < k) (u : Mem) (h : R i u) :
      ∃ v, Runs B I (set A D) u v 1 ∧ v 51 = i ∧ R (i+1) (write v 51 (i+1)) := by
    obtain ⟨hx,hy⟩ := body u h.2.1 i hil h.1
    have hu := hx.save hy (hg i hil) fa fd
    have hs : moved F k (F i) := Or.inr ⟨_,hil,rfl⟩
    refine ⟨_,hu,(write_ne (ha i).symm ..).trans h.1,write_eq ..,
      (h.2.1.set _ hs).set _ (Or.inl rfl),?_⟩
    intro j hj
    rw [write_ne (ha j)]
    by_cases he : j = i
    · subst j;rw [write_eq]
    rw [write_ne (hi.ne he)]
    exact h.2.2 _ (by omega)
  obtain ⟨v,hv,_,hw,he⟩ := scanning R (fun j _ u h => ⟨h.1,bound u h.2.1⟩)
    hk step init (fb := fh)
  exact ⟨v,hv.weaken (by omega),hw,he⟩

theorem loc_unique (d : ℕ) : Function.Injective (loc d) := by
  intro i j h
  unfold loc at h
  omega

theorem moved.reg (d k : ℕ) (hi : i < 128) (he : i ≠ 51) :
    ¬moved (loc d) k i :=
  fun h => stripe.reg hi d k (h.resolve_left he)

theorem moved.col (hd : d < 32) (ha : a < 32) (he : a ≠ d) (k i : ℕ) :
    ¬moved (loc d) k (loc a i) :=
  fun h => stripe.sep ha hd he i k (h.resolve_left (by unfold loc;omega))

theorem moved.past (d k i : ℕ) (hi : k ≤ i) :
    ¬moved (loc d) k (loc d i) := by
  rintro (h|⟨j,hj,h⟩) <;> unfold loc at * <;> omega

end DSA.RAM.Grouping
