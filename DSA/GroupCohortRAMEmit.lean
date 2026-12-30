/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMLog

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι] {a : ι} {o : Out ι}

theorem Log.change (h : Log D m ys o t) (I : Words) (hc : Heads D ys t j a)
    (hs : Sound o j) (hx : finalKey D a ≠ 0) :
    Runs B I Cohort.change t (write t 14 (advance o (finalKey D a))) 2 ∧
      0 < advance o (finalKey D a) ∧ advance o (finalKey D a) ≤ B := by
  obtain ⟨hj,_⟩ := hc.active
  have hn := (hj.trans_eq hc.perm.length_eq).trans_le D.len
  have := hs.size
  have := hs.count
  have := hs.prev
  have ht := (register h.report.prev).equal (hc.read I).1
  unfold advance
  split
  next he =>
    have hh := ht.use (d := inc 14) he ((register h.report.count).assign 14 (by omega))
    exact ⟨hh,by omega,by omega⟩
  next he =>
    have hh := ht.miss (c := set (.lit 14) (reg 14)) he
      (bump h.report.count (by omega))
    exact ⟨hh,by omega,by omega⟩

theorem finalKey_le (D : Data ι B) {a : ι} (hi : a ∈ D.xs) : finalKey D a ≤ B := by
  unfold finalKey mask
  split
  · exact Nat.zero_le _
  · exact (mark_le hi).trans D.len

def extend (t : Mem) (c k i l : ℕ) :=
  write (write (write (write (write t 14 c) (loc 7 l) i) (loc 8 l) (c-1)) 20 k) 15 (l+1)

omit [DecidableEq ι] in
theorem Recorded.extend (h : Recorded D o t) (hi : o.ids.length = o.names.length) (hx : k ≠ 0) :
    Recorded D (addOne o a k) (Cohort.extend t (advance o k) k (D.tag a) o.names.length) := by
  rw [addOne,ite_eq_right hx]
  unfold Cohort.extend
  constructor
  · rw [write_ne (by decide),write_ne (by decide),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_ne (by decide)]; exact h.length
  · rw [write_ne (by decide),write_ne (by decide),write_ne (by unfold loc;omega),
      write_ne (by unfold loc;omega),write_eq]
  · rw [write_eq];simp
  · rw [write_ne (by decide),write_eq]
  · exact ((((h.rr.low (by decide) _).other _ _ (by decide) (by decide) (by decide)).other
      _ _ (by decide) (by decide) (by decide)).low (by decide) _).low (by decide) _
  · exact ((((h.names.low (by decide) _).pushTag a).other _ _ (by decide)
      (by decide) (by decide)).low (by decide) _).low (by decide) _
  · have hh := ((((h.ids.low (i := 14) (by decide) (advance o k)).other (k := 7) o.names.length
      (D.tag a) (by decide) (by decide) (by decide)).push (advance o k-1)).low
      (i := 20) (by decide) k).low (i := 15) (by decide) (o.names.length+1)
    rw [hi] at hh
    exact hh

set_option maxRecDepth 8192 in
theorem Log.putGroup (h : Log D m ys o t) (I : Words) (hc : Heads D ys t j a)
    (hs : Sound o j) (hx : finalKey D a ≠ 0) :
    ∃ v, Runs B I emit t v 7 ∧ v 16 = j ∧ Log D m ys (addOne o a (finalKey D a)) v := by
  obtain ⟨hj,he⟩ := hc.active
  have hi := hc.perm.mem_iff.mp (List.mem_of_getElem he)
  have hn := (hj.trans_eq hc.perm.length_eq).trans_le D.limit
  have := hs.size
  have hl : o.names.length < D.n := by omega
  have hb := D.small.trans D.bound
  have hd := D.space
  obtain ⟨h₁,hp,hm⟩ := h.change I hc hs hx
  let c := advance o (finalKey D a)
  let l := o.names.length
  have hv := hc.low 14 (by decide) (by decide) c
  have hv' : (write t 14 c) 15 = l := (write_ne (by decide) _ _).trans h.report.total
  have h₂ := (at_loc (register hv') 7).save (hv.read I).2 ((D.tag_lt _ hi).le.trans hb)
  have hw := hv.table 7 (by unfold results;decide) hl (D.tag a)
  let w := write (write t 14 c) (loc 7 l) (D.tag a)
  have hw' : w 15 = l := (write_ne (by unfold loc;omega) _ _).trans hv'
  have hw'' : w 14 = c := (write_ne (by unfold loc;omega) _ _).trans (write_eq ..)
  have h₃ := (at_loc (register (I := I) hw') 8).save ((register hw'').sub (lit 1) hp)
    ((Nat.sub_le _ _).trans hm)
  have hz := hw.table 8 (by unfold results;decide) hl (c-1)
  have h₄ := (hz.read I).1.assign 20 (finalKey_le D hi)
  have hh : write (write w (loc 8 l) (c-1)) 20 (finalKey D a) 15 = l :=
    (write_ne (by decide) _ _).trans ((write_ne (by unfold loc;omega) _ _).trans hw')
  have h₅ := bump (I := I) hh (hl.trans_le hb)
  have hr := ((hc.read I).1.equal (lit 0)).miss (c := Cohort.putResidual) hx
    (h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅))))
  have hu := (hz.low 20 (by decide) (by decide) (finalKey D a)).low 15
    (by decide) (by decide) (l+1)
  refine ⟨extend t c (finalKey D a) (D.tag a) l,hr,hu.cursor,?_,hu.order,hu.keys,?_⟩
  · exact ((((h.frame.low _ (by decide)).table _ (by decide) (by unfold results;decide) hl).table
      _ (by decide) (by unfold results;decide) hl).low _ (by decide)).low _ (by decide)
  · exact h.report.extend hs.ids hx

def publish := zero 5 ▷ zero 14 ▷ zero 15 ▷ zero 20 ▷ scan 16 (reg 13) emit

def publishCost (k : ℕ) := 1+(1+(1+(1+(1+(k*9+1)))))

theorem publish_spec (I : Words) (h : Input D m) (hk : Stored D (finalKey D) m)
    (ho : InOrder D m ys) (hp : ys.Perm D.xs) :
    ∃ t, Runs B I publish m t (publishCost D.xs.length) ∧ Frame D results m t ∧
      Recorded D (render D (blank ι) ys) t := by
  let R (zs : List ι) (t : Mem) := t 16 = zs.length ∧ Log D m ys (render D (blank ι) zs) t
  have ha := D.space
  have hi : R [] (write (write (write (write (write m 5 0) 14 0) 15 0) 20 0) 16 0) := by
    refine ⟨write_eq ..,Log.tick ?_ _⟩
    refine ⟨((((Frame.refl D results m).write _ (.inl rfl)).low _ (by decide)).low _
      (by decide)).low _ (by decide),
      (((ho.write (by omega) _).write (by omega) _).write (by omega) _).write (by omega) _,
      (((hk.write (by omega) _).write (by omega) _).write (by omega) _).write (by omega) _,?_⟩
    constructor <;> simp [render,blank,write,Col]
  have step (zs : List ι) (a : ι) (ws) (he : ys = zs ++ a::ws) (t : Mem) (ht : R zs t) :
      ∃ v, Runs B I emit t v 7 ∧ v 16 = zs.length ∧ R (zs++[a]) (write v 16 (zs.length+1)) := by
    have hc : Heads D ys t zs.length a :=
      ⟨ht.2.input h,ht.2.order,ht.2.keys,ht.1,hp,point he⟩
    have hx : ∃ v, Runs B I emit t v 7 ∧ v 16 = zs.length ∧
        Log D m ys (addOne (render D (blank ι) zs) a (finalKey D a)) v := by
      by_cases hh : finalKey D a = 0
      · exact ht.2.putResidual I hc (render_sound D zs) hh
      · exact ht.2.putGroup I hc (render_sound D zs) hh
    obtain ⟨v,hv,hv',hv''⟩ := hx
    refine ⟨v,hv,hv',by simp [write_eq],?_⟩
    rw [render_append]
    exact hv''.tick _
  obtain ⟨t,ht,_,hf⟩ := scanningList R (hp.length_eq.le.trans D.len)
    (fun _ _ _ h' => ⟨h'.1,(h'.2.input h).count.trans hp.length_eq.symm⟩) step hi
  rw [hp.length_eq] at ht
  exact ⟨t,((lit 0).assign 5 (Nat.zero_le B)).seq (((lit 0).assign 14 (Nat.zero_le B)).seq
    (((lit 0).assign 15 (Nat.zero_le B)).seq (((lit 0).assign 20 (Nat.zero_le B)).seq ht))),
    hf.frame,hf.report⟩

end DSA.RAM.Grouping.Cohort
