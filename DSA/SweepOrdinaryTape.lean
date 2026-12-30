/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedRun
public import DSA.BoxMachineHull

@[expose] public section

/-!
# Writing the ordinary boxes

Each group is stacked in identifier order. A request emits the
box containing its bottom, including the list of all members.
Repeated copies of the same block are discarded.
-/
namespace DSA.Machine.Tiny.Stacking

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.SweepTape (TinyInput tinyCode Block blockCode Catalog)
open DSA.Machine.Boxing (Item itemCode boxesCode)
open DSA.Machine.Boxing.Layers (lo hi lo_time hi_time)

def number (p : TinyInput) (i : Item) := ⌊weight zero p.2 i / p.1^18⌋₊

def position (p : TinyInput) (i : Item) :=
  (i.2,weight zero p.2 i - (number p i : ℚ)*p.1^18)

def members (p : TinyInput) (j : ℕ) :=
  (p.2.filter fun i => decide (number p i = j)).map (position p)

def block (p : TinyInput) (j : ℕ) : Block :=
  ((lo p.2,hi p.2,p.1^18),members p j)

def output (p : TinyInput) : List Block := p.2.map fun i => block p (number p i)

def blocks (p : ℚ × List (List Item)) : List Block :=
  (p.2.flatMap fun s => output (p.1,s)).dedup

theorem number_time : ComputableInPolyTime (fun p : TinyInput × Item => number p.1 p.2)
    (encProd tinyCode itemCode) encNat := by
  have hn := (weight_time zero_time).comp ((fst tinyCode itemCode).snd'.prod (snd _ _))
  have h := Boxing.floor_time.comp (rat_div' hn (rat_pow' (fst _ _).fst' (const 18)))
  exact h.of_enc_eq fun _ => rfl

theorem position_time : ComputableInPolyTime (fun p : TinyInput × Item => position p.1 p.2)
    (encProd tinyCode itemCode) SweepTape.boundCode := by
  have hn := (weight_time zero_time).comp ((fst tinyCode itemCode).snd'.prod (snd _ _))
  have ht := rat_mul' (rat_natCast.comp number_time) (rat_pow' (fst _ _).fst' (const 18))
  exact (snd _ _).snd'.prod (rat_sub' hn ht)

theorem members_time : ComputableInPolyTime (fun p : TinyInput × ℕ => members p.1 p.2)
    (encProd tinyCode encNat) (encList SweepTape.boundCode) := by
  apply mapWith position_time (fst _ _)
  apply filterWithInput (fst _ _).snd'
  have hf := fst (encProd tinyCode encNat) itemCode
  have he := decide_eq' (number_time.comp (hf.fst'.prod (snd _ _))) hf.snd'
  exact he.of_enc_eq fun _ => rfl

theorem block_time : ComputableInPolyTime (fun p : TinyInput × ℕ => block p.1 p.2)
    (encProd tinyCode encNat) blockCode := by
  have h := fst tinyCode encNat
  exact ((lo_time.comp h.snd').prod ((hi_time.comp h.snd').prod
    (rat_pow' h.fst' (const 18)))).prod members_time

theorem output_time : ComputableInPolyTime output tinyCode (encList blockCode) :=
  mapWith (block_time.comp ((fst _ _).prod number_time)) id' (snd _ _)

theorem blocks_time : ComputableInPolyTime blocks (encProd encRat boxesCode)
    (encList blockCode) :=
  dedup (flatMapWithInput (snd _ _) (output_time.comp ((fst _ _).fst'.prod (snd _ _))))

variable {ι γ : Type} {Y : Instance γ} {tag : ι ↪ ℕ}
    {host : ι → γ} {offset : ι → ℚ} {bs : List Block}

def subtag (tag : ι ↪ ℕ) (S : Finset ι) : ↥S ↪ ℕ :=
  ⟨fun i => tag i.val,fun _ _ h => Subtype.ext (tag.injective h)⟩

theorem catalog (m : γ → List SweepTape.Bound)
    (hs : Function.Surjective host)
    (hm : ∀ b j u, (j,u) ∈ m b ↔ ∃ i, tag i = j ∧ host i = b ∧ offset i = u)
    (hb : ∀ v, v ∈ bs ↔ ∃ b, ((Y.start b,Y.stop b,Y.height b),m b) = v)
    (hn : bs.Nodup) : Nonempty (Catalog Y tag host offset bs) := by
  let row : γ → Block := fun b => ((Y.start b,Y.stop b,Y.height b),m b)
  have hj : Function.Injective row := by
    intro b c he
    obtain ⟨i,hi⟩ := hs b
    have hu := (hm b (tag i) (offset i)).mpr ⟨i,rfl,hi,rfl⟩
    rw [show m b = m c from congrArg Prod.snd he] at hu
    obtain ⟨j,hj,hc,_⟩ := (hm c _ _).mp hu
    exact hi.symm.trans ((congrArg host (tag.injective hj)).symm.trans hc)
  choose g hg using fun v : {v // v ∈ bs} => (hb _).mp v.property
  have he : (bs.attach.map g).map row = bs := by
    rw [List.map_map]
    have h : row ∘ g = Subtype.val := funext hg
    rw [h,List.attach_map_subtype_val]
  refine ⟨⟨bs.attach.map g,?_,?_,m,hm,he.symm⟩⟩
  · exact List.Nodup.of_map row (he.symm ▸ hn)
  · intro b
    have h : row b ∈ (bs.attach.map g).map row := by rw [he]; exact (hb _).mpr ⟨b,rfl⟩
    obtain ⟨a,ha,hab⟩ := List.mem_map.mp h
    exact hj hab ▸ ha

end DSA.Machine.Tiny.Stacking
