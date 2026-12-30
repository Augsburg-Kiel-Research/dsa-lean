/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMScan
public import DSA.GroupCohortRAMEndpoint

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


open DSA.Machine.Tiny

variable [DecidableEq ι] {b : Bool}

def value (D : Data ι B) (b : Bool) :=
  cumulative D.X D.tag (endpoint D b) D.xs

def dst (b : Bool) := if b then 10 else 9

theorem dst_bound (b : Bool) : 9 ≤ dst b ∧ dst b ≤ 10 := by cases b <;> decide

def Values (D : Data ι B) (b : Bool) (t : Mem) :=
  ∀ i ∈ D.xs, Code D.s (value D b i) (t (loc (dst b) (D.tag i)))

theorem Values.preserve (h : Values D b m) (g : Frame D P m t)
    (hp : ¬P (dst b)) : Values D b t := by
  intro i hi
  rw [g.col ((dst_bound b).2.trans_lt (by decide)) hp (D.tag_lt i hi)]
  exact h i hi

theorem prefix_rank {i : ι} {ws : List ι} (hp : ys.Perm D.xs)
    (hs : ys.Pairwise (fun i j => before D.tag (endpoint D b) i j = true))
    (he : ys = zs ++ i::ws) :
    value D b i = (zs.map D.X.height).sum := by
  have hn := hp.nodup_iff.mpr D.nodup
  have hi : i ∈ D.xs := hp.mem_iff.mp (by simp [he])
  rw [value,cumulative_eq _ _ _ D.nodup hi,rank]
  have hz : zs.Nodup := by rw [he] at hn; exact (List.nodup_append.mp hn).1
  rw [← List.sum_toFinset _ hz]
  congr 1
  ext j
  simp only [Finset.mem_filter,List.mem_toFinset,← hp.mem_iff,he,List.mem_append,List.mem_cons]
  rw [he] at hs
  obtain ⟨_,hr,hl⟩ := List.pairwise_append.mp hs
  constructor
  · rintro ⟨hj,h⟩
    rcases hj with hj|rfl|hj
    · exact hj
    · simp [before] at h
    · have := before_trans h ((List.pairwise_cons.mp hr).1 j hj)
      simp [before] at this
  · exact fun hj => ⟨.inl hj,hl j hj i List.mem_cons_self⟩

omit [DecidableEq ι] in
theorem prefix_le (hp : ys.Perm D.xs) (hz : zs.Sublist ys) :
    (zs.map D.X.height).sum ≤ 1 := by
  refine ((hz.map D.X.height).sum_le_sum ?_).trans
    ((hp.map D.X.height).sum_eq.le.trans D.mass)
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (D.X.pos i).le

theorem value_le (b : Bool) {i : ι} (hi : i ∈ D.xs) : value D b i ≤ 1 := by
  have h := (cumulative_spec D.X D.tag (endpoint D b) D.nodup).high i
    (List.mem_toFinset.mpr hi)
  rw [List.sum_toFinset _ D.nodup] at h
  exact (le_add_of_nonneg_right (D.X.pos i).le).trans (h.trans D.mass)

omit [DecidableEq ι] in
theorem encoded_le {z : ℚ} (h : Code D.s z j) (hz : z ≤ 1) : j ≤ D.s :=
  (h.le (show Code D.s 1 D.s by simp [Code]) D.scale).mpr hz

structure Acc (D : Data ι B) (b : Bool) (m : Mem) (ys zs : List ι) (t : Mem) : Prop where
  frame : Frame D (· = dst b) m t
  order : InOrder D t ys
  cursor : t 16 = zs.length
  total : Code D.s (zs.map D.X.height).sum (t 17)
  values : ∀ i ∈ zs, Code D.s (value D b i) (t (loc (dst b) (D.tag i)))

theorem Acc.input (h : Acc D b m ys zs t) (g : Input D m) : Input D t := by
  have := dst_bound b
  exact g.preserve h.frame (by omega)

def incr (b : Bool) := set (addr (dst b) (sorted (reg 16))) (reg 17) ▷
  set (.lit 17) (reg 17 + row 2 (sorted (reg 16)))

def rankTime (b : Bool) := byKey (fillTime b) ▷ zero 17 ▷ scan 16 (reg 13) (incr b)

def rankCost (k cap : ℕ) := sortCost k cap + (1+(1+(k*4+1)))

set_option maxRecDepth 8192 in
theorem Acc.step {i : ι} {ws : List ι}
    (h : Acc D b m ys zs t) (g : Input D m) (I : Words) (hp : ys.Perm D.xs)
    (hs : ys.Pairwise (fun i j => before D.tag (endpoint D b) i j = true))
    (he : ys = zs ++ i::ws) :
    ∃ v, Runs B I (incr b) t v 2 ∧ v 16 = zs.length ∧
      Acc D b m ys (zs++[i]) (write v 16 (zs.length+1)) := by
  have hi : i ∈ D.xs := hp.mem_iff.mp (by simp [he])
  have ht := D.tag_lt i hi
  have ha := D.space
  have hd := dst_bound b
  have hd' : dst b < 32 := by omega
  have hx := D.loc_lt hd' ht
  have hu := h.input g
  have hc : Term B I t (sorted (reg 16)) (D.tag i) := h.order.current hu hp h.cursor he
  have hv : Code D.s (value D b i) (t 17) := by rw [prefix_rank hp hs he]; exact h.total
  have hb := (encoded_le hv (value_le b hi)).trans (D.large.trans D.bound)
  have h₁ := (at_loc hc (dst b)).save (register (i := 17) rfl) hb
    (by cases b <;> decide) (by decide)
  let a := loc (dst b) (D.tag i)
  let v := write t a (t 17)
  have hf : Frame D (· = dst b) m v := h.frame.table _ hd' rfl ht
  have hu' : Input D v := g.preserve hf (by omega)
  have ho : InOrder D v ys := h.order.write hx _
  have heq : v 16 = zs.length := (write_ne (by unfold a loc;omega) _ _).trans h.cursor
  have hr : Term B I v (sorted (reg 16)) (D.tag i) := ho.current hu' hp heq he
  have hsum : Code D.s ((zs++[i]).map D.X.height).sum (t 17 + v (loc 2 (D.tag i))) := by
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_singleton]
    exact h.total.add (hu'.weight _ hi)
  have hz : (zs++[i]).Sublist ys := by
    rw [he,show zs ++ i::ws = (zs++[i]) ++ ws by simp]
    exact List.sublist_append_left ..
  have hb' := (encoded_le hsum (prefix_le hp hz)).trans (D.large.trans D.bound)
  have he' : v 17 = t 17 := write_ne (by unfold a loc;omega) _ _
  have h₂ := ((register he').add ((at_loc hr 2).get (show v (loc 2 (D.tag i)) = _ from rfl))).assign 17 hb'
  have h₃ := h₁.seq h₂
  refine ⟨write v 17 (t 17 + v (loc 2 (D.tag i))),h₃,(write_ne (by decide) _ _).trans heq,
    (hf.low _ (by decide)).low _ (by decide),(ho.write (by omega) _).write (by omega) _,?_,?_,?_⟩
  · simp [write_eq]
  · rw [write_ne (by decide),write_eq]; exact hsum
  · intro j hj
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
    rcases List.mem_append.mp hj with hj|hj
    · have hne : D.tag j ≠ D.tag i := D.tag.injective.ne (by
        intro e
        have := (List.pairwise_append.mp (he ▸ hs)).2.2 _ hj i List.mem_cons_self
        simp [e,before] at this)
      unfold v a
      rw [write_ne (by unfold loc;omega)]
      exact h.values j hj
    · have hh := List.mem_singleton.mp hj
      subst j
      unfold v a
      rw [write_eq]
      exact hv

theorem rankTime_spec (I : Words) (g : Input D m) (b : Bool) :
    ∃ t, Runs B I (rankTime b) m t (rankCost D.xs.length D.cap) ∧
      Frame D (· = dst b) m t ∧ Values D b t := by
  obtain ⟨u,ys,hu,hf,ho,hp,hs⟩ := sortTime_spec I g b
  have ha := D.space
  have hi : Acc D b m ys [] (write (write u 17 0) 16 0) :=
    ⟨((hf.any _).low _ (by decide)).low _ (by decide),
      (ho.write (by omega) _).write (by omega) _,write_eq ..,
      by rw [write_ne (by decide),write_eq]; exact Code.zero _,by simp⟩
  obtain ⟨t,ht,he⟩ := scanningList (Acc D b m ys) (hp.length_eq.le.trans D.len)
    (fun _ _ _ h => ⟨h.cursor,(h.input g).count.trans hp.length_eq.symm⟩)
    (fun _ _ _ ha _ h => h.step g I hp hs ha) hi
  rw [hp.length_eq] at ht
  exact ⟨t,hu.seq (((lit 0).assign 17 (Nat.zero_le B)).seq ht),he.frame,
    fun i hx => he.values _ (hp.mem_iff.mpr hx)⟩


end DSA.RAM.Grouping.Cohort
