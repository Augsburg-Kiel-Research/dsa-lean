/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFlips

@[expose] public section

/-!
# Four transitions in a monochromatic piece at two slots

Orient time from the first class's slot to the other slot. Each
transition has a witness between those two slots. Comparing the four
witnesses always gives four vertices of alternating class active at a
common slot, even if an intermediate block has several vertices.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {x z : ℚ} {q : Bool}

theorem Core.obstruction (h : Core X A S x z q) (hs : Single X y A S 2)
    {a b c d e f g k : ι}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (he : e ∈ A) (hf : f ∈ A) (hg : g ∈ A) (hk : k ∈ A)
    (hab : Arc X y a b) (hbc : y b ≤ y c) (hcd : Arc X y c d)
    (hde : y d ≤ y e) (hef : Arc X y e f) (hfg : y f ≤ y g) (hgk : Arc X y g k)
    (ca : bit S a = q) (cb : bit S b ≠ q) (cc : bit S c ≠ q) (cd : bit S d = q)
    (ce : bit S e = q) (cf : bit S f ≠ q) (cg : bit S g ≠ q) (ck : bit S k = q) : False := by
  have xa := (h _ ha).1 ca
  have zb := (h _ hb).2 cb
  have zc := (h _ hc).2 cc
  have xd := (h _ hd).1 cd
  have xe := (h _ he).1 ce
  have zf := (h _ hf).2 cf
  have zg := (h _ hg).2 cg
  have xk := (h _ hk).1 ck
  obtain ⟨u,mu,au,bu⟩ := internal xa zb hab.1
  obtain ⟨w,mw,dw,cw⟩ := internal xd zc (X.meet_symm hcd.1)
  obtain ⟨p,mp,ep,fp⟩ := internal xe zf hef.1
  obtain ⟨v,mv,kv,gv⟩ := internal xk zg (X.meet_symm hgk.1)
  have hac := hab.2.trans_le hbc
  have hbd := hbc.trans_lt hcd.2
  have hce := hcd.2.trans_le hde
  have hdf := hde.trans_lt hef.2
  have heg := hef.2.trans_le hfg
  have hfk := hfg.trans_lt hgk.2
  rcases le_total (stamp x z v) (stamp x z u) with vu|uv
  · rcases le_total (stamp x z u) (stamp x z w) with uw|wu
    · exact no_four hs ha hb hd hg hab.2 hbd (hdf.trans_le hfg)
        (ca ▸ cb.symm) (cd ▸ cb) (cd ▸ cg.symm)
        au bu (from_left xd dw mu uw) (from_right zg gv mu vu)
    rcases le_total (stamp x z v) (stamp x z w) with vw|wv
    · exact no_four hs ha hc hd hg hac hcd.2 (hdf.trans_le hfg)
        (ca ▸ cc.symm) (cd ▸ cc) (cd ▸ cg.symm)
        (from_left xa au mw wu) cw dw (from_right zg gv mw vw)
    rcases le_total (stamp x z v) (stamp x z p) with vp|pv
    · exact no_four hs ha hc he hg hac hce heg
        (ca ▸ cc.symm) (ce ▸ cc) (ce ▸ cg.symm)
        (from_left xa au mv vu) (from_right zc cw mv wv) (from_left xe ep mv vp) gv
    rcases le_total (stamp x z p) (stamp x z w) with pw|wp
    · exact no_four hs ha hc hd hf hac hcd.2 hdf
        (ca ▸ cc.symm) (cd ▸ cc) (cd ▸ cf.symm)
        (from_left xa au mw wu) cw dw (from_right zf fp mw pw)
    · exact no_four hs ha hc he hf hac hce hef.2
        (ca ▸ cc.symm) (ce ▸ cc) (ce ▸ cf.symm)
        (from_left xa au mp (pv.trans vu)) (from_right zc cw mp wp) ep fp
  · rcases le_total (stamp x z v) (stamp x z p) with vp|pv
    · exact no_four hs hb he hg hk (hbd.trans_le hde) heg hgk.2
        (ce ▸ cb) (ce ▸ cg.symm) (ck ▸ cg)
        (from_right zb bu mv uv) (from_left xe ep mv vp) gv kv
    rcases le_total (stamp x z u) (stamp x z p) with up|pu
    · exact no_four hs hb he hf hk (hbd.trans_le hde) hef.2 hfk
        (ce ▸ cb) (ce ▸ cf.symm) (ck ▸ cf)
        (from_right zb bu mp up) ep fp (from_left xk kv mp pv)
    rcases le_total (stamp x z u) (stamp x z w) with uw|wu
    · exact no_four hs hb hd hf hk hbd hdf hfk
        (cd ▸ cb) (cd ▸ cf.symm) (ck ▸ cf)
        bu (from_left xd dw mu uw) (from_right zf fp mu pu) (from_left xk kv mu uv)
    rcases le_total (stamp x z p) (stamp x z w) with pw|wp
    · exact no_four hs hc hd hf hk hcd.2 hdf hfk
        (cd ▸ cc) (cd ▸ cf.symm) (ck ▸ cf)
        cw dw (from_right zf fp mw pw) (from_left xk kv mw (wu.trans uv))
    · exact no_four hs hc he hf hk hce hef.2 hfk
        (ce ▸ cc) (ce ▸ cf.symm) (ck ▸ cf)
        (from_right zc cw mp wp) ep fp (from_left xk kv mp pv)

theorem Core.reverse (h : Core X A S x z q) : Core X A S z x (!q) := by
  intro i hi
  refine ⟨fun he => (h _ hi).2 ?_, fun hn => (h _ hi).1 ?_⟩
  · rw [he]; cases q <;> decide
  · cases h₁ : bit S i <;> cases h₂ : q <;> simp_all only [Bool.not_false,Bool.not_true]

theorem Core.no_tail (h : Core X A S x z q) (hs : Single X y A S 2)
    (ht : Tail X y A S 4 i) : False := by
  obtain ⟨g,k,hg,hk,hgk,h₄,_,_,ht⟩ := ht
  obtain ⟨e,f,he,hf,hef,h₃,hfg',hfg,ht⟩ := ht
  obtain ⟨c,d,hc,hd,hcd,h₂,hde',hde,ht⟩ := ht
  obtain ⟨a,b,ha,hb,hab,h₁,hbc',hbc,_⟩ := ht
  have aux {x z : ℚ} {r : Bool} (hr : Core X A S x z r) (ha' : bit S a = r) : False := by
    have opp {u v w : Bool} (hu : u ≠ v) (hv : v ≠ w) : u = w := by
      cases u <;> cases v <;> cases w <;> simp_all only [ne_eq,not_true_eq_false]
    have cb : bit S b ≠ r := ha' ▸ h₁.symm
    have cc : bit S c ≠ r := hbc' ▸ cb
    have cd : bit S d = r := opp h₂.symm cc
    have ce : bit S e = r := hde' ▸ cd
    have cf : bit S f ≠ r := ce ▸ h₃.symm
    have cg : bit S g ≠ r := hfg' ▸ cf
    have ck : bit S k = r := opp h₄.symm cg
    exact hr.obstruction hs ha hb hc hd he hf hg hk hab hbc hcd hde hef hfg hgk
      ha' cb cc cd ce cf cg ck
  by_cases he : bit S a = q
  · exact aux h he
  · apply aux h.reverse
    cases h₁ : bit S a <;> cases h₂ : q <;> simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false]

theorem Core.three (h : Core X A S x z q) (hs : Single X y A S 2) :
    Budget X y A (change S) 3 := by
  intro i c hp
  obtain ⟨n,rfl⟩ := hp.integral
  by_contra! hlt
  have hn : 3 < n := by exact_mod_cast hlt
  exact h.no_tail hs (hp.transitions 4 (Nat.cast_le.mpr hn))

end
end DSA.Batch.Change
