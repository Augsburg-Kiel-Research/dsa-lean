/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMRank

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι]

structure Grid (D : Data ι B) (m : Mem) : Prop where
  input : Input D m
  values : ∀ b, Values D b m

theorem Grid.safe (g : Grid D m) (h : Frame D Empty m t) : Grid D t :=
  ⟨g.input.safe h,fun b => (g.values b).preserve h id⟩

def grid := rankTime false ▷ rankTime true

def geom (d : ℕ) := d = 9 ∨ d = 10

theorem grid_spec (I : Words) (h : Input D m) :
    ∃ t, Runs B I grid m t (rankCost D.xs.length D.cap + rankCost D.xs.length D.cap) ∧
      Frame D geom m t ∧ Grid D t := by
  obtain ⟨u,hu,h₁,hv⟩ := rankTime_spec I h false
  obtain ⟨t,ht,h₂,hw⟩ := rankTime_spec I (h.preserve h₁ (by decide)) true
  have hh : Frame D geom m t :=
    (h₁.mono (fun _ h => .inl h)).trans (h₂.mono (fun _ h => .inr h))
  refine ⟨t,hu.seq ht,hh,h.preserve hh (by unfold geom;decide),?_⟩
  rintro (_|_)
  · exact hv.preserve h₂ (by decide)
  · exact hw

def resid (D : Data ι B) (i : ι) :=
  decide (value D false i < D.τ^3 ∨ value D true i < D.τ^3)

def bucket (D : Data ι B) (b : Bool) (i : ι) := ⌊value D b i / D.τ^6⌋₊

def code (D : Data ι B) (i : ι) := (bucket D false i,bucket D true i)

def radix (D : Data ι B) (i : ι) := bucket D false i * (D.s+1) + bucket D true i + 1

def mask (D : Data ι B) (f : ι → ℕ) (i : ι) := if resid D i then 0 else f i

def key (D : Data ι B) := mask D (radix D)

theorem bucket_le (g : Grid D m) (b : Bool) {i : ι} (hi : i ∈ D.xs) :
    bucket D b i ≤ D.s := by
  rw [bucket,← (g.values b i hi).div g.input.width D.scale]
  exact (Nat.div_le_self _ _).trans (encoded_le (g.values b i hi) (value_le b hi))

theorem radix_le (g : Grid D m) {i : ι} (hi : i ∈ D.xs) : radix D i < D.cap := by
  have := Nat.mul_le_mul_right (D.s+1) (bucket_le g false hi)
  have := bucket_le g true hi
  unfold radix Data.cap U
  rw [Nat.add_mul D.s 1,one_mul]
  omega

theorem key_eq (g : Grid D m) {i j : ι} (hi : i ∈ D.xs) (hj : j ∈ D.xs)
    (h₁ : resid D i = false) (h₂ : resid D j = false) :
    key D i = key D j ↔ code D i = code D j := by
  simp only [key,mask,h₁,h₂,Bool.false_eq_true,ite_false,code,Prod.mk.injEq,radix]
  constructor
  · intro eq
    have := bucket_le g true hi
    have := bucket_le g true hj
    rcases lt_trichotomy (bucket D false i) (bucket D false j) with hh|hh|hh
    · have h := Nat.mul_le_mul_right (D.s+1) hh
      rw [Nat.succ_mul] at h
      omega
    · rw [hh] at eq
      exact ⟨hh,by omega⟩
    · have h := Nat.mul_le_mul_right (D.s+1) hh
      rw [Nat.succ_mul] at h
      omega
  · rintro ⟨h,h'⟩
    rw [h,h']

theorem key_zero (D : Data ι B) (i : ι) : key D i = 0 ↔ resid D i = true := by
  simp [key,mask,radix]

def left := row 9 (label (reg 16))
def right := row 10 (label (reg 16))

def fillKey (e : E) :=
  disjunction (branch .less left (reg 11)) (branch .less right (reg 11))
    (set slot (.lit 0)) (set slot e)

def number :=
  left / reg 12 * (reg 8 + E.lit 1) + right / reg 12 + E.lit 1

theorem check_resid (g : Grid D m) (I : Words) (hj : j < D.xs.length) (hc : m 16 = j) :
    Checks B I m (disjunction (branch .less left (reg 11)) (branch .less right (reg 11)))
      (resid D D.xs[j] = true) 2 := by
  have he : Term B I m (label (reg 16)) (D.tag D.xs[j]) := g.input.label (register hc) hj
  have h₁ := ((at_loc he 9).get rfl).lt (register (i := 11) rfl)
  have h₂ := ((at_loc he 10).get rfl).lt (register (i := 11) rfl)
  have ht := fun b => (g.values b _ (List.getElem_mem hj)).lt g.input.cut D.scale
  exact (h₁.or h₂).congr ((or_congr (ht false) (ht true)).trans decide_eq_true_iff.symm)

theorem sortKey_spec {e : E}
    (g : Grid D m) (hh : ∀ i ∈ D.xs, f i ≤ D.cap)
    (step : ∀ t, Frame D Empty m t → ∀ j (hj : j < D.xs.length), t 16 = j →
      Term B I t e (f D.xs[j])) (he : Fit e := by decide) :
    ∃ t ys, Runs B I (byKey (fillKey e)) m t (sortCost D.xs.length D.cap) ∧
      Frame D Empty m t ∧ Stored D (mask D f) t ∧ InOrder D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (By D (mask D f)) := by
  refine byKey_spec g.input (fun i hi => by unfold mask; split; exact Nat.zero_le _;exact hh i hi) ?_
  intro t hf j hj hc
  have hs : Term B I t slot (D.a+j) :=
    (register (g.safe hf).input.base).add (register hc)
  have ht := check_resid (g.safe hf) I hj hc
  unfold mask
  split
  · have hrun := ht.use (d := set slot e) (by assumption) (hs.save (lit 0) (Nat.zero_le B))
    exact hrun
  · have hrun := ht.miss (c := set slot (.lit 0)) (by assumption) (hs.save (step t hf j hj hc)
      ((hh _ (List.getElem_mem hj)).trans D.bound) (by decide) he)
    exact hrun

theorem sortGrid_spec (I : Words) (g : Grid D m) :
    ∃ t ys, Runs B I (byKey (fillKey number)) m t (sortCost D.xs.length D.cap) ∧
      Frame D Empty m t ∧ Stored D (key D) t ∧ InOrder D t ys ∧ ys.Perm D.xs ∧ ys.Pairwise (By D (key D)) := by
  refine sortKey_spec g (fun _ hi => (radix_le g hi).le) ?_
  intro t hf j hj hc
  have h := g.safe hf
  have hi := List.getElem_mem (l := D.xs) hj
  have he : Term B I t (label (reg 16)) (D.tag D.xs[j]) := h.input.label (register hc) hj
  have ht := D.positive
  have hw : 0 < t 12 := ((Code.zero D.s).lt h.input.width D.scale).mpr (by positivity)
  have hv (b) := (((at_loc he (dst b)).get rfl).div (register (i := 12) rfl) hw).eq
    ((h.values b _ hi).div h.input.width D.scale)
  exact (((hv false).mul ((register h.input.units).add (lit 1))).add (hv true)).add (lit 1)

end DSA.RAM.Grouping.Cohort
