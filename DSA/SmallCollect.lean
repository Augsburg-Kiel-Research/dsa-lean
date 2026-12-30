/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallCarry

@[expose] public section

/-!
# Collecting equal-height trays

A partition by a finite list of keys adds the error fees of the keys.
One more use of unit boxing incurs a fee proportional to the output
height, with a universal coefficient even for the first, dyadic stage.
-/
namespace DSA.Box.Fine
open Algorithm (Trays Good join blank level)
open Finset

def price (p : ℕ) : ℚ := 6000000000 * (p:ℚ) * ((p.log2:ℚ)+1)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {p a b : ℕ}
    {u h r e : ℚ} {v : Trays ι} {xs : List ι}

structure Bound (X : Instance ι) (u : ℚ) (xs : List ι) (v : Trays ι) (r e : ℚ) : Prop where
  good : Good X u xs v
  load : ∀ t, charge X u v.groups t ≤ r * amount X xs t + e

theorem priced_column (hp : 8 ≤ p) (hu : 0 < u) (ha : 0 < a) (ha' : a ≤ 4*p)
    (hd : xs.Nodup) (hm : ∀ i ∈ xs, Near p (u/2^level h (X.height i)) (X.height i)) :
    Bound X (a*u) xs (column X p h u a xs) (rate p) (price p * (a*u)) := by
  obtain ⟨hg,hl⟩ := column_bound hp hu ha ha' hd hm
  refine ⟨hg,fun t => (hl t).trans (add_le_add_right ?_ _)⟩
  have hw : 0 ≤ u * a * p * ((p.log2:ℚ)+1) := by positivity
  unfold reserveTail tailPoly price
  norm_num
  linarith

theorem Bound.step (hg : Bound X u xs v r e) (hp : 8 ≤ p) (hu : 0 < u)
    (hb : 0 < b) (hb' : b ≤ 4*p) (hd : xs.Nodup) :
    Bound X (b*u) xs (lift X u b p v) (factor p*r) (factor p*e + price p*(b*u)) := by
  have hp0 : 0 < p := by omega
  obtain ⟨hg',hl⟩ := lift_spec hd hg.good hu hb hp0
  refine ⟨hg',fun t => (hl t).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hg.load t) (show 0 ≤ factor p by unfold factor; positivity)
  have h₂ : (loss b p : ℚ) * u ≤ price p * (b*u) := by
    have hu' : (loss b p:ℚ) ≤ 672*b*p*((p.log2:ℚ)+1) := by
      exact_mod_cast (show loss b p ≤ 672*b*p*(p.log2+1) by
        simpa [accuracy] using loss_bound hb' 0)
    apply (mul_le_mul_of_nonneg_right hu' hu.le).trans
    unfold price
    linarith [show 0 ≤ (b:ℚ)*p*((p.log2:ℚ)+1)*u by positivity]
  change factor p * _ + _ ≤ _
  linarith

def collect (ks : List ℕ) (f : ℕ → Trays ι) : Trays ι :=
  (ks.map f).foldr join (blank ι)

def part (xs : List ι) (tag : ι → ℕ) (k : ℕ) := xs.filter fun i => decide (tag i = k)

theorem collect_bound {ks : List ℕ} {tag : ι → ℕ} {f : ℕ → Trays ι} {err : ℕ → ℚ}
    (hn : ks.Nodup) (htags : ∀ i ∈ xs, tag i ∈ ks)
    (hf : ∀ k ∈ ks, Bound X u (part xs tag k) (f k) r (err k)) :
    Bound X u xs (collect ks f) r (∑ k ∈ ks.toFinset, err k) := by
  induction ks generalizing xs with
  | nil =>
    have he : xs = [] := by
      exact List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using htags i hi
    rw [he]
    constructor
    · constructor <;> simp [collect,blank]
    · simp [collect,blank,amount,charge]
  | cons k ks ih =>
    obtain ⟨hk,hn⟩ := List.nodup_cons.mp hn
    let pred := fun i => decide (tag i = k)
    let rest := xs.filter fun i => !pred i
    have hp : (part xs tag k ++ rest).Perm xs := List.filter_append_perm pred xs
    have htags' (i : ι) (hi : i ∈ rest) : tag i ∈ ks := by
      obtain ⟨hi,hne⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (htags i hi)).resolve_left (by simpa [pred] using hne)
    have hpart (j : ℕ) (hj : j ∈ ks) : part rest tag j = part xs tag j := by
      unfold part rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      have hne : j ≠ k := fun he => hk (he ▸ hj)
      by_cases he : tag i = j <;> simp [pred,he,hne]
    have hr := ih hn htags' (fun j hj => by
      rw [hpart j hj]
      exact hf j (List.mem_cons_of_mem k hj))
    have hl := hf k (List.mem_cons_self ..)
    rw [List.toFinset_cons,sum_insert (by simpa using hk)]
    refine ⟨hl.good.join hr.good hp,fun t => ?_⟩
    change charge X u ((f k).groups ++ (collect ks f).groups) t ≤ _
    rw [amount_split X hp,charge_append]
    linarith [hl.load t,hr.load t]

end DSA.Box.Fine
