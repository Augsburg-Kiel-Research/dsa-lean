/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderTotals

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

open DSA.Parameters

variable {B D n : ℕ} {S : Sheet n} {m : Mem}

def beginParams :=
  set (.lit 12) (E.lit 32768 * param) ▷
  set (.lit 14) (reg 12 * (E.lit 160000 * reg 12 * E.size (reg 12))) ▷
  multiply 15 12 (10^6) 36 ▷
  multiply 16 15 2 49 ▷
  multiply 17 15 2 406 ▷
  set (.lit 18) (E.lit 1 + reg 17)

def startCost := 1+(1+(multCost 36+(multCost 49+(multCost 406+1))))

theorem begin_frame {p : ℕ} {I : Words} (read : Term B I m param p) (hd : 1024 ≤ D) (hb : 2^(D^6) ≤ B) (hp : precision p = D) :
    ∃ t, Runs B I beginParams m t startCost ∧ Current D 0 t ∧ Frame m t := by
  obtain ⟨_,_,hdest,_,h₁,h₂,h₃,h₄,h₅⟩ := scale_bound hd hb
  have hd' := D_pos hd
  have hs : 0 < base D := by have := base_large hd;omega
  have hw : D.size = D.log2+1 := by
    exact le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le hd'.ne'))
  have hx := (((lit 32768).mul read).eq hp).assign 12
    (by omega)
  let u := write m 12 D
  have hu : u 12 = D := write_eq ..
  have r := register (B := B) (I := I) hu
  have hy := ((r.mul (((lit 160000).mul r).mul r.size)).eq
    (show D*(160000*D*D.size) = classes D by rw [hw];rfl)).assign 14 h₅
  let v := write u 14 (classes D)
  have he : v 12 = D := (write_ne (by decide) _ _).trans hu
  have hl : v 14 = classes D := write_eq ..
  have hb' : base D = 10^6*D^36 := by rw [base,stages,← pow_mul]
  rw [hb'] at h₃
  obtain ⟨a,ha,ha',ha''⟩ := multiply_run I 15 (10^6) 36 he hd' h₃ (by omega)
  rw [← hb'] at ha'
  obtain ⟨b,hb,hb',hb''⟩ := multiply_run I 16 2 49 ha' hs h₁ (by omega)
  have heb : b 15 = base D := (hb'' _ (by decide) (by decide)).trans ha'
  obtain ⟨c,hc,hc',hc''⟩ := multiply_run I 17 2 406 heb hs h₂ (by omega)
  have hnum : c 17 = count (base D) 0 := by
    rw [hc',count,pow_zero,mul_one,rows,show 406 = 400+6 by rfl,pow_add,mul_left_comm]
  have ht : 1+count (base D) 0 = partialSum (base D) 0 := by simp [partialSum]
  have hg := (((lit 1).add (register (I := I) hnum)).eq ht).assign 18
    ((partial_bound _ (Nat.zero_le _)).trans hdest)
  have hh := hx.seq (hy.seq (ha.seq (hb.seq (hc.seq hg))))
  refine ⟨_,hh,⟨?_,?_,?_,?_,?_,write_eq ..⟩,?_⟩
  · rw [write_ne (by decide),hc'' _ (by decide) (by decide),hb'' _ (by decide) (by decide),
      ha'' _ (by decide) (by decide),he]
  · rw [write_ne (by decide),hc'' _ (by decide) (by decide),hb'' _ (by decide) (by decide),
      ha'' _ (by decide) (by decide),hl]
  · rw [write_ne (by decide),hc'' _ (by decide) (by decide),heb]
  · rw [write_ne (by decide),hc'' _ (by decide) (by decide),hb']
  · rw [write_ne (by decide),hnum]

  intro j hj hz
  rw [write_ne (by omega),hc'' j (by omega) hz,hb'' j (by omega) hz,ha'' j (by omega) hz]
  unfold v u
  rw [write_ne (by omega),write_ne (by omega)]

theorem begin_run (m : Mem) (hd : 1024 ≤ D) (hb : 2^(D^6) ≤ B) (hp : precision S.p = D) :
    ∃ t, Runs B S.data beginParams m t startCost ∧ Current D 0 t := by
  obtain ⟨t,ht,he,_⟩ := begin_frame (m := m) (param_term (S := S)) hd hb hp
  exact ⟨t,ht,he⟩

def endParams :=
  set (.lit 19) (E.lit (10^5) * (reg 15 * reg 15) * reg 17 * reg 18) ▷
  multiply 13 19 1 40

theorem end_frame (I : Words) (h : Current D (D+1) m) (hd : 1024 ≤ D) (hb : 2^(D^6) ≤ B) :
    ∃ t, Runs B I endParams m t (1+multCost 40) ∧ Config (header D) t ∧
      t 19 = Parameters.precision D (base D) ∧ Frame m t := by
  obtain ⟨ht,hp,_,_,_,_,_,hg,_⟩ := scale_bound hd hb
  have hs : 0 < base D := by have := base_large hd;omega
  have r := register (B := B) (I := I) h.scale
  have ha := ((((lit (10^5)).mul (r.mul r)).mul (register h.number)).mul (register h.total))
  have hx := (ha.eq (y := Parameters.precision D (base D)) (by rw [← pow_two];rfl)).assign 19 hp
  let u := write m 19 (Parameters.precision D (base D))
  have hu : u 19 = Parameters.precision D (base D) := write_eq ..
  have hv : 1*(Parameters.precision D (base D))^40 ≤ B := by rw [one_mul];exact ht
  obtain ⟨t,hw,he,hf⟩ := multiply_run I 13 1 40 hu (precision_pos _ hs) hv (by omega)
  rw [one_mul] at he
  refine ⟨_,hx.seq hw,⟨?_,he,?_⟩,(hf _ (by decide) (by decide)).trans hu,?_⟩
  · rw [hf _ (by decide) (by decide)]
    exact (write_ne (by decide) _ _).trans h.degree
  · rw [hf _ (by decide) (by decide)]
    exact (write_ne (by decide) _ _).trans h.levels
  intro j hj hz
  rw [hf j (by omega) hz]
  exact write_ne (by omega) _ _

theorem end_run (I : Words) (h : Current D (D+1) m) (hd : 1024 ≤ D) (hb : 2^(D^6) ≤ B) :
    ∃ t, Runs B I endParams m t (1+multCost 40) ∧ Config (header D) t := by
  obtain ⟨t,ht,he,_⟩ := end_frame I h hd hb
  exact ⟨t,ht,he⟩

end DSA.RAM.Peak.Order
