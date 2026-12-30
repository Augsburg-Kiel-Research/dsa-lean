/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Source
public import DSA.Hardness.Scale

@[expose] public section

/-!
# Canonical inputs of the timed reduction

Every row, including every padding row, has a fixed index. Sorting
the residual copies after reserving the distinguished coordinates
specifies the three lists independently of any matching.
-/

namespace DSA.Hardness.Triples

variable {M V b : ℕ} (p : ℕ) (F : Formula M V)

theorem onto (g : Fin 3) : Function.Surjective (values p F g) := by
  obtain ⟨_,_,hc⟩ := padded_cover p F
  exact covered_surjective _ (by decide : 0 < 2) hc g

def witnesses (g : Fin 3) : Fin (21*M+p) → Fin (6*M+p) :=
  distinguishedRanks (values p F g) (onto p F g)

theorem canonical_lists : Lists (values p F) (witnesses p F) := by
  have good (g) := distinguished_spec (values p F g) (onto p F g)
  exact ⟨fun g => (good g).1,fun g => (good g).2.1,fun g => (good g).2.2⟩

theorem canonical_source (hb : F.Bounded b) : Source F b (values p F) (witnesses p F) :=
  ⟨by omega,padded_degree p F,canonical_lists p F,padded_cover p F,
    fun _ => padded_perfect p F,padded_sound p F hb⟩

namespace Basic

def depth (M : ℕ) := Nat.clog 3 (2*(21*M)-1)
def extra (M : ℕ) := (3^(depth M)+1)/2 - 21*M
def rows (M : ℕ) := 21*M + extra M
def bits (M : ℕ) := Nat.clog 2 (rows M)
def start (M : ℕ) := max 1 (Nat.clog 3 (bits M))
def peak (M : ℕ) := (2*rows M-1)*(840*bits M)

theorem row_bounds (hM : 0 < M) : 21*M ≤ rows M ∧ rows M ≤ 63*M := by
  obtain ⟨_,_,_,_⟩ := padding hM
  unfold rows extra depth
  omega

theorem scale (hM : 0 < M) : Prefix.Scale (rows M) (depth M) (bits M) (start M) (peak M) := by
  refine ⟨by have := (row_bounds hM).1; omega,?_,rfl,rfl,rfl⟩
  obtain ⟨_,ht,_,_⟩ := padding hM
  unfold rows extra depth
  omega

end Basic
end DSA.Hardness.Triples
