/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMReturn

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

namespace Recovery
variable {f' : ℕ → ℕ} {K : ℕ}

theorem emitted_length (l r f : ℕ → ℕ) (b h d : ℕ) (js : List Recover.Job) :
    (Recover.output l r f b h d js).length = 3*js.length := by
  induction js generalizing h d with
  | nil => rfl
  | cons z js ih =>
    rw [Recover.output]
    dsimp only
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem aux_code (f : ℕ → ℕ) (b d : ℕ) (gs : List (List ℕ)) :
    words (unitCode d (gs.map fun g => Box.Fast.bundle g.reverse (fun i => f i % b))) =
      Recover.code f b d gs := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,unitCode,Recover.code]
    rw [← ih]
    simp only [words,List.map_append,List.map_flatMap,Box.Fast.bundle,List.flatMap_map]
    rfl

theorem recovery_eq (h : Recover.Ranked X l r) (f : ℕ → ℕ) (b K : ℕ) (xs : List ℕ) :
    words (unitCode 1 (auxiliaryGroups X b f K xs)) =
      Recover.output l r f b 0 0 (Recover.jobs X b f K xs) := by
  rw [Recover.jobs_eq h]
  exact aux_code _ _ _ _


def stageTape := append (single (reg 132)) (vector 152)
def stage := staged Embed.recover 169 stageTape (E.lit 3 * length 166)

theorem stage_spec (h : Params B W n b s X l r m) (hl : Labels n xs)
    (hw : 10+10*xs.length ≤ W) (hf : ∀ i ∈ xs, f' i < K) (hk : K ≤ W)
    (hx : Pair B 166 167 xs f' m)
    (ha : Buffer B m 152 (Recover.payload l r f' (Recover.jobs X b f' K xs))) (I : Words) :
    Produces B I stage m (10000*traffic W xs.length) auxWork
      (fun u => Buffer B u 169 (unitCode 1 (auxiliaryGroups X b f' K xs))) := by
  let js := Recover.jobs X b f' K xs
  let tape := b :: Recover.payload l r f' js
  let ys := unitCode 1 (auxiliaryGroups X b f' K xs)
  have he : words ys = Recover.output l r f' b 0 0 js := recovery_eq h.ranked _ _ _ _
  have hp : (js.map Prod.snd).Perm xs := Recover.jobs_perm X hf
  have hn : js.length = xs.length := by simpa only [List.length_map] using hp.length_eq
  have hy : ys.length = 3*xs.length := by
    have := congrArg List.length he
    rw [words,List.length_map,emitted_length,hn] at this
    exact this
  have ht : tape.length = 5*xs.length+1 := by rw [List.length_cons,Recover.payload_length,hn]
  have hs : ∀ z ∈ js, Recover.Small l r f' W z := by
    intro z hz
    have hz' := hp.mem_iff.mp (List.mem_map_of_mem hz)
    have hi := hl _ hz'
    exact ⟨hi.le.trans h.labels,(h.cap _ hi).1.le,(h.cap _ hi).2,(hf _ hz').le.trans hk⟩
  have hb : b ≤ W := (Nat.le_mul_of_pos_right _ h.sp).trans h.product
  have hv : Describes B I m stageTape tape :=
    (single_spec (fun _ hg => register (hg.reg h.rows)) (hb.trans h.space)).append
      (ha.describes ha.bound)
  let k := 16*Strips.width W+(js.length+1)*Recover.clock W+1
  have hc : Produces B I stage m (stagedCost stageTape tape.length k) (changes 169)
      (fun u => Vector u 169 ys) := by
    refine staged_spec hv ?_ ?_ ?_
    · intro t hg
      rw [hy]
      exact (lit 3).mul (hg.vector hx.labels.toVector (by decide)).length
    · have h₀ : 3 ≤ Recover.clock W := by
        have := Recover.clock_le W
        have := Strips.two W
        omega
      have := Nat.mul_le_mul_left (js.length+1) h₀
      unfold k
      omega
    · intro t hg hu
      rw [he]
      unfold k at hu
      exact Embed.recover_spec I hg (by omega) h.space h.bp hb (by omega) hs
  refine hc.weaken ?_ (by unfold changes dest auxWork;omega) ?_
  · have h₁ := traffic_len W xs.length
    have h₂ := (unit_le W).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos xs.length))
    have h₃ : (stageTape.part (reg 1)).cost = 2 := by decide
    unfold stagedCost makeCost callCost tabCost k Recover.clock
    rw [ht,hn,h₃,mul_assoc 128]
    unfold traffic unitCost at *
    linarith
  · intro u hg hu
    refine ⟨hu,?_⟩
    have hfit : Embed.Fits W (words ys) := by
      rw [he]
      exact Embed.output_fits h.bp hb (by omega) hs 0
    intro i hi
    exact (Int.ofNat_le.mp (hfit _ (List.mem_map_of_mem hi)).2).trans h.space

end Recovery

end DSA.RAM.UnitHeap
