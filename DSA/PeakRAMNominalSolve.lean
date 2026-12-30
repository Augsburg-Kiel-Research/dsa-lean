/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalFields

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

open Restore Reduction

variable {n d b w B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)}
    {γ : Type} [Fintype γ] {Y : Instance γ} {l : Layout X d Y} {f : Fractions l}
    {e : γ ≃ Fin b} {hd : 0 < d} {m : Mem} {ε : ℚ}

omit [Fintype γ] in
theorem fractions_bound (h : Catalogue f e w m) (hm : Small B m) :
    ∀ i, f.num i ≤ B ∧ f.den i ≤ B := by
  intro i
  rw [← h.num i,← h.den i]
  exact ⟨hm _,hm _⟩

theorem encoded_bound (hd : 0 < d) (h : Catalogue f e w m) (hm : Small B m)
    (hn : 2*n+1 ≤ B) : (encoding hd f e).Fits B := by
  intro i
  change f.upper i ≤ _ ∧ f.lower i ≤ _
  unfold Fractions.upper Fractions.lower
  split
  · exact fractions_bound h hm _
  omega

def firstPart (M : ℕ) (xs : List ℤ) := (xs.take (2+3*M)).toArray
def lastPart (M : ℕ) (xs : List ℤ) := xs.drop (2+3*M)

theorem split (hc : Compressed X d Y) (hd : 0 < d) (f : Fractions l)
    (e : γ ≃ Fin b) (w : ℕ) :
    let F := table hd f e w
    let ys := F.problem ++ F.back
    firstPart (size X d b) ys = prepared (packet hd l e) hd ∧
    ∀ zs, insertOutput (lastPart (size X d b) ys) zs = backInput (encoding hd f e) zs := by
  let F := table hd f e w
  have hh : 2+3*size X d b = F.problem.length := by
    simp [F,Table.problem,output]
    omega
  change firstPart _ (F.problem ++ F.back) = _ ∧ ∀ zs, insertOutput
    (lastPart _ (F.problem ++ F.back)) zs = _
  rw [firstPart,lastPart,hh,List.take_left,List.drop_left]
  exact ⟨front hc hd f e w,tail hd f e w⟩

theorem prepare_nominal (I : Words) (hc : Compressed X d Y) (hd : 0 < d)
    (h : Persistent X d w m) (g : Catalogue f e w m) (hw : 0 < w) (hm : Small B m)
    (hn : 2*n+1 ≤ B) (hb : integerBound (Restore.degree d) ≤ B) :
    let A := packet hd l e
    ∃ t ys, Emits B I assemble m t ys (cost n A.m) ∧ firstPart A.m ys = prepared A hd ∧
      ∀ zs, insertOutput (lastPart A.m ys) zs = backInput (encoding hd f e) zs := by
  have v := room hc hd f e hw hn hb (fractions_bound g hm)
  obtain ⟨t,ht⟩ := assemble_run I v (fields hc hd h g)
  exact ⟨t,_,ht,split hc hd f e w⟩

def Finished (X : Instance (Fin n)) (ε : ℚ) (hd : 0 < d)
    (A : Machine.SweepTape.Projection n) (c : Encoding X d A) (B : ℕ) (ys : List ℤ) :=
  let Z := reduced A d hd
  let K := ⌈Z.peak⌉₊
  let I := firstPart A.m ys
  let z := Order.optimize I A.m K
  let J := insertOutput (lastPart A.m ys) (result z)
  let r := runFor decoder.program J (Restore.work n d B)
  I = prepared A hd ∧ Order.Optimal I Z K ∧ Order.integerTime A.m K ≤ searchTime n d ∧
  J = backInput c (result z) ∧ r.status = .halted ∧ r.time ≤ Restore.work n d B ∧
  ∃ (y : Fin n → ℕ) (H : ℝ), result r = output y ∧
    (∀ i, y i ≤ 64*n^2*d) ∧ X.Approx (1+ε) (fun i => (Near.step X d:ℝ)*y i) H

omit [Nonempty (Fin n)] in
theorem finish {A : Machine.SweepTape.Projection n} {c : Encoding X d A} {ys : List ℤ}
    (hu : Combined X ε A hd c B) (hf : firstPart A.m ys = prepared A hd)
    (hb : ∀ zs, insertOutput (lastPart A.m ys) zs = backInput c zs) :
    Finished X ε hd A c B ys := by
  obtain ⟨ho,ht,y,C,hy,hopt,he,ha⟩ := hu
  obtain ⟨_,hs,hr,_,hz,hw,H,hH⟩ := ha
  unfold Finished
  dsimp only
  rw [hf,hb,he]
  exact ⟨rfl,ho,ht,rfl,hs,hr,_,H,hz,hw,hH⟩

theorem solve (I : Words) (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d)
    (hc : Compressed X d Y) (h : Persistent X d w m) (g : Catalogue f e w m)
    (hw : 0 < w) (hm : Small B m) (hn : 2*n+1 ≤ B)
    (hb : integerBound (Restore.degree d) ≤ B) :
    let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
    let A := packet hd' l e
    ∃ t ys, Emits B I assemble m t ys (cost n A.m) ∧
      cost n A.m ≤ 100*(n+1) ∧ Finished X ε hd' A (encoding hd' f e) B ys := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨t,ys,ht,hf,hb'⟩ := prepare_nominal I hc hd' h g hw hm hn hb
  have hz : PacketSpec (Restore.normalized X d) (Near.quarter d) (packet hd' l e) :=
    full_packet he hd hc l (ids X hd' e)
  have hu := combined he h1 hd hz _ (encoded_bound hd' g hm hn)
  exact ⟨t,ys,ht,cost_bound hz.count,finish hu hf hb'⟩

end DSA.RAM.Peak.Nominal
