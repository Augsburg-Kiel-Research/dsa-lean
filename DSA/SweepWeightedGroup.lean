/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepRanks
public import DSA.BoxMachineGroup

@[expose] public section

/-!
# Grouping one weighted cohort

This specializes the single-cohort estimate to the actual lists generated
by the machine. The two bucket numbers are encoded in binary.
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Ordinary Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.SweepTape (TinyInput tinyCode)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {J : Finset ι} {τ : ℚ}

def fibers (r : Ranks X J) (τ : ℚ) : Finset (Finset ι) :=
  let A := r.ordinary (τ^3)
  let code := r.index (τ^6)
  (A.image code).image fun g => A.filter (fun i => code i = g)

theorem fibers_spec (ht : 0 < τ) (h1 : τ ≤ 1) (r : Ranks X J)
    {m : ℚ} (hm : ∀ i ∈ J, X.Active i m) (hj : ∑ i ∈ J, X.height i ≤ 1)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    Family X τ J (r.residual (τ^3)) (fibers r τ) := by
  let A := r.ordinary (τ^3)
  let code := r.index (τ^6)
  let group := fun g => A.filter (fun i => code i = g)
  let G := (A.image code).image group
  have mem (C : Finset ι) (hc : C ∈ G) : ∃ i ∈ A, group (code i) = C := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact ⟨i,hi,rfl⟩
  have hsub {C : Finset ι} (hc : C ∈ G) : C ⊆ A := by
    obtain ⟨i,hi,rfl⟩ := mem C hc
    exact filter_subset _ _
  have hor (C : Finset ι) (hc : C ∈ G) (i : ι) (hi : i ∈ C) : C = group (code i) := by
    obtain ⟨j,hj,rfl⟩ := mem C hc
    rw [(mem_filter.mp hi).2]
  change Family X τ J _ G
  refine ⟨filter_subset _ _,?_,?_,?_,?_,?_,?_⟩
  · have he : G.biUnion id = A := by
      ext i
      rw [mem_biUnion]
      constructor
      · rintro ⟨C,hc,hi⟩
        exact hsub hc hi
      · intro hi
        exact ⟨group (code i),mem_image_of_mem _ (mem_image_of_mem _ hi),mem_filter.mpr ⟨hi,rfl⟩⟩
    rw [he]
    ext i
    simp [A,Ranks.ordinary,Ranks.residual]
    tauto
  · intro C hc U hu i hi hi'
    exact (hor C hc i hi).trans (hor U hu i hi').symm
  · intro C hc
    obtain ⟨i,hi,rfl⟩ := mem C hc
    exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  · exact fun C hc => ⟨m,fun i hi => hm i (mem_filter.mp (hsub hc hi)).1⟩
  · intro t
    apply le_trans _ (r.estimates ht h1 hm hj hh t).1
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (X.pos i).le)
    intro i hi
    obtain ⟨C,hc,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hc,j,hj',ha⟩ := mem_filter.mp hc
    obtain ⟨hi,hna⟩ := mem_filter.mp hi
    have he : code j = code i := (mem_filter.mp (hor C hc i hi ▸ hj' : j ∈ group (code i))).2
    exact mem_filter.mpr ⟨hsub hc hi,mem_image.mpr
      ⟨j,mem_filter.mpr ⟨hsub hc hj',ha⟩,he⟩,hna⟩
  · intro t
    have hinc : present X G t ⊆ (r.present (τ^3) (τ^6) t).image group := by
      intro C hc
      obtain ⟨hc,i,hi,ha⟩ := mem_filter.mp hc
      exact mem_image.mpr ⟨code i,mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hsub hc hi,ha⟩,rfl⟩,(hor C hc i hi).symm⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hinc).trans card_image_le)) (by positivity)).trans (r.estimates ht h1 hm hj hh t).2

def residual (p : TinyInput) (i : Boxing.Item) :=
  decide (weight left p.2 i < p.1^3) || decide (weight right p.2 i < p.1^3)

def bucket (p : TinyInput) (i : Boxing.Item) :=
  (⌊weight left p.2 i / p.1^6⌋₊,⌊weight right p.2 i / p.1^6⌋₊)

def normal (p : TinyInput) := p.2.filter fun i => !residual p i

def batch (p : TinyInput) : Boxing.Group :=
  let ys := normal p
  let keys := (ys.map (bucket p)).dedup
  (p.2.filter (residual p),keys.map fun g => ys.filter fun i => decide (bucket p i = g))

abbrev pairCode := encProd encNat encNat

theorem residual_time : ComputableInPolyTime (fun p : TinyInput × Boxing.Item => residual p.1 p.2)
    (encProd tinyCode Boxing.itemCode) encBool := by
  have hs := (fst tinyCode Boxing.itemCode).snd'.prod (snd _ _)
  have ht := rat_pow' (fst tinyCode Boxing.itemCode).fst' (const 3)
  exact bool_or.comp ((rat_lt' ((weight_time left_time).comp hs) ht).prod
    (rat_lt' ((weight_time right_time).comp hs) ht))

theorem bucket_time : ComputableInPolyTime (fun p : TinyInput × Boxing.Item => bucket p.1 p.2)
    (encProd tinyCode Boxing.itemCode) pairCode := by
  have hs := (fst tinyCode Boxing.itemCode).snd'.prod (snd _ _)
  have ht := rat_pow' (fst tinyCode Boxing.itemCode).fst' (const 6)
  have h := (Boxing.floor_time.comp (rat_div' ((weight_time left_time).comp hs) ht)).prod
    (Boxing.floor_time.comp (rat_div' ((weight_time right_time).comp hs) ht))
  exact h.of_enc_eq fun _ => rfl

theorem normal_time : ComputableInPolyTime normal tinyCode (encList Boxing.itemCode) :=
  filterWith (bool_not.comp residual_time) id' (snd _ _)

theorem batch_time : ComputableInPolyTime batch tinyCode Boxing.groupCode := by
  have hk := dedup (mapWith bucket_time id' normal_time)
  apply ComputableInPolyTime.prod (filterWith residual_time id' (snd _ _))
  apply mapWithInput hk
  apply filterWithInput (normal_time.comp (fst _ _))
  have hf := fst (encProd tinyCode pairCode) Boxing.itemCode
  have he := decide_eq' (bucket_time.comp (hf.fst'.prod (snd _ _))) hf.snd'
  exact he.of_enc_eq fun _ => rfl

def labels (gs : List (List ι)) := gs.toFinset.image List.toFinset

theorem batch_spec [Fintype ι] (tag : ι ↪ ℕ) {xs : List ι} {m : ℚ}
    (ht : 0 < τ) (h1 : τ ≤ 1) (hp : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hx : xs.Nodup) (hm : ∀ i ∈ xs, X.Active i m) :
    ∃ (rs : List ι) (gs : List (List ι)),
      batch (τ,xs.map (Boxing.item X tag)) =
        (rs.map (Boxing.item X tag),gs.map (List.map (Boxing.item X tag))) ∧
      rs.Sublist xs ∧ (∀ s ∈ gs, s.Sublist xs) ∧
      Family X τ xs.toFinset rs.toFinset (labels gs) ∧
      ∑ i ∈ rs.toFinset, X.height i ≤ 2*(τ^3+τ^40) := by
  let r := endpoints X tag xs.toFinset
  let q := τ^3
  let d := τ^6
  let p := fun i => decide (r.left i < q ∨ r.right i < q)
  let rs := xs.filter p
  let ys := xs.filter fun i => !p i
  let ks := (ys.map (r.index d)).dedup
  let gs := ks.map fun g => ys.filter fun i => decide (r.index d i = g)
  have hr : rs.toFinset = r.residual q := by ext; simp [rs,p,Ranks.residual]
  have hy : ys.toFinset = r.ordinary q := by ext; simp [ys,p,Ranks.ordinary]
  have hb : labels gs = fibers r τ := by
    unfold labels gs ks
    rw [List.toFinset_map,List.toFinset_dedup,List.toFinset_map,Finset.image_image]
    simp only [Function.comp_def,List.toFinset_filter,decide_eq_true_eq]
    rw [hy]
    rfl
  have hc : ∀ i ∈ xs.toFinset, X.Active i m := fun i hi => hm i (List.mem_toFinset.mp hi)
  have hv : ∑ i ∈ xs.toFinset, X.height i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (show xs.toFinset ⊆ X.live m from fun i hi =>
      X.mem_live.mpr (hc i hi)) (fun j _ _ => (X.pos j).le)).trans ((X.load_le_peak m).trans hp)
  refine ⟨rs,gs,?_,List.filter_sublist,?_,?_,?_⟩
  · have he (i : ι) : residual (τ,xs.map (Boxing.item X tag)) (Boxing.item X tag i) = p i := by
      simp only [residual,weight_eq _ _ _ hx,p]
      rfl
    have hg (i : ι) : bucket (τ,xs.map (Boxing.item X tag)) (Boxing.item X tag i) =
        r.index d i := by
      simp only [bucket,weight_eq _ _ _ hx]
      rfl
    simp only [batch,normal,List.filter_map,List.map_map,Function.comp_def,he,hg,gs,ks,ys,rs]
  · intro s hs
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hs
    exact List.filter_sublist.trans List.filter_sublist
  · rw [hr,hb]
    exact fibers_spec ht h1 r hc hv (fun i _ => hh i)
  · rw [hr]
    exact r.residual_le (by unfold q; positivity) (by positivity) (fun i _ => hh i)

end DSA.Machine.Tiny
