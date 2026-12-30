/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeOrder
public import DSA.SmallMerge

@[expose] public section

/-!
# Polynomial-time summaries for heights one, two and three
-/
namespace DSA.Machine.Boxing.Fine.Three
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine.Three (keys Class key arity classes unit_height groups)
open DSA.Box.Algorithm (sing)
open Layers (Result resultCode Agrees merge merge_time encode)

abbrev Data := ℕ × Item × List Item
abbrev code := encProd encNat (encProd itemCode (encList itemCode))
abbrev inner := encProd code encUnary

def pick (k : ℕ) (xs : List Item) := xs.filter fun i => decide (⌊i.1.2.2⌋₊ = k)

def part (p : Data × ℕ) : Result :=
  step (6/p.2) p.1.1 p.2 p.1.2.1 ((pick p.2 p.1.2.2).map (fun i => [i]),0)

def all (p : Data) := merge (keys.map fun k => part (p,k))

theorem pick_time : ComputableInPolyTime (fun p : ℕ × List Item => pick p.1 p.2)
    (encProd encUnary (encList itemCode)) (encList itemCode) := by
  have hi := snd encUnary itemCode
  have he := decide_eq' (floor_time.comp hi.fst'.snd'.snd') (unary_to_binary.comp (fst _ _))
  exact filterWith he (fst _ _) (snd _ _)

theorem part_time : ComputableInPolyTime part inner resultCode := by
  have hp := id' (encIn := inner)
  have hk := hp.snd'
  have hu := rat_natCast.comp (unary_to_binary.comp hk)
  have hb := unary_div' (const 6) hk
  have hx := pick_time.comp (hk.prod hp.fst'.snd'.snd')
  have hs := ComputableInPolyTime.map ((cons itemCode).comp (id'.prod (const [])))
  have ht := step_time.comp ((hb.prod hp.fst'.fst').prod
    (hu.prod (hp.fst'.snd'.fst'.prod ((hs.comp hx).prod (const 0)))))
  apply ht.of_enc_eq
  intro p
  simp only [Function.comp_def,part]

theorem all_time : ComputableInPolyTime all code resultCode :=
  merge_time.comp (mapWith part_time id' (const keys))

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {s : ℕ} {xs : List ι}

theorem all_spec (tag : ι ↪ ℕ) (i : ι) (hs : 2 ≤ s) (hn : xs.Nodup)
    (hx : ∀ j ∈ xs, Class (X.height j)) :
    Agrees X tag 6 i xs (groups X s xs)
      (all (s,item X tag i,xs.map (item X tag))) := by
  apply merge_spec (key := Box.Fine.Three.key X) (ks := keys)
    (g := fun k => part ((s,item X tag i,xs.map (item X tag)),k)) (by decide) hn (classes hx)
  intro k hk
  obtain ⟨hk',hb,_,hmul⟩ := arity hk
  let ys := Box.Fine.part xs (Box.Fine.Three.key X) k
  have hkn : ys.Nodup := hn.filter _
  have hg := (Box.Fine.singles_spec (unit_height (k := k) hx)).1
  have he : pick k (xs.map (item X tag)) = ys.map (item X tag) := by
    rw [pick,List.filter_map]
    rfl
  have ha : Agrees X tag k i ys (sing ys)
      ((pick k (xs.map (item X tag))).map (fun i => [i]),0) := by
    rw [he]
    refine ⟨hg,?_,fun l hl hi => rfl,fun _ => rfl⟩
    simp [sing,encode,Box.singles]
  have ht := step_spec ha hkn (by exact_mod_cast hk') hb (by omega : 0 < s)
  rw [show (↑(6/k:ℕ):ℚ)*k = 6 by exact_mod_cast hmul] at ht
  exact ht

end DSA.Machine.Boxing.Fine.Three
