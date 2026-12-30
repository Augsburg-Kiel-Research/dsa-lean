/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectFloor

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Stretch and reserve the large intervals, once for all time parts.
The second rounding is applied to the height, not the top. -/

variable {ι : Type} {X : Instance ι} {p : Params} {y : ι → ℝ} {H : ℝ}

structure Layout (X : Instance ι) (p : Params) where
  addr : ι → Seg
  size : ∀ i, X.height i ≤ width (addr i)
  exactSize : ∀ i, X.height i ≤ p.η → width (addr i) = X.height i
  sep : ∀ i j, i ≠ j → X.Meet i j → Apart (addr i) (addr j)

theorem Layout.proper (D : Layout X p) (i) : Proper (D.addr i) :=
  sub_pos.mp ((X.pos i).trans_le (D.size i))

structure Frame (X : Instance ι) (p : Params) (y : ι → ℝ)
    (H : ℝ) extends Layout X p where
  U : ℚ
  one : 1 ≤ U
  cap : (U:ℝ) ≤ (1+p.b)*H
  inRange : ∀ i, Contains (0,U) (addr i)
  grid : Finset ℚ
  count : grid.card ≤ p.G
  wall : ∀ i, p.η < X.height i → ∀ x, x = (addr i).1 ∨ x = (addr i).2 →
    x ∈ grid ∨ x = U
  valid : ∀ A, AddressDepth X y A p.q → Valid (A.image addr) 0 U p.q

def up (w x : ℚ) : ℚ := ⌈x / w⌉₊ * w

theorem up_le {w x : ℚ} (hw : 0 < w) (hx : 0 ≤ x) : up w x ≤ x + w := by
  have hh := (Nat.ceil_lt_add_one (div_nonneg hx hw.le)).le
  have ht := mul_le_mul_of_nonneg_right hh hw.le
  rwa [add_mul,div_mul_cancel₀ _ hw.ne',one_mul] at ht

theorem le_up {w : ℚ} (hw : 0 < w) (x : ℚ) : x ≤ up w x :=
  (div_le_iff₀ hw).mp (Nat.le_ceil _)

def reserve (p : Params) (w u v : ℚ) : Seg :=
  if v ≤ p.η then (u,u+v) else (up w u, up w u + up w v)

theorem reserve_spec {w u v : ℚ} (hw : 0 < w) (hl : 2*w ≤ p.b*p.η)
    (hu : 0 ≤ u) (hv : 0 < v) :
    u ≤ (reserve p w u v).1 ∧
    (reserve p w u v).2 ≤ u + (1+p.b)*v ∧
    v ≤ width (reserve p w u v) ∧
    (v ≤ p.η → width (reserve p w u v) = v) := by
  unfold reserve width
  split
  · simp only
    exact ⟨le_rfl,by linarith [mul_pos p.bp hv],by linarith,fun _ => by ring⟩
  next h =>
    simp only
    refine ⟨le_up hw _,?_,?_,fun h' => (h h').elim⟩
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) p.bp.le,
        up_le hw hu,up_le hw hv.le]
    linarith [le_up hw v]

def walls (G : ℕ) (w : ℚ) := (range G).image (fun i : ℕ => (i:ℚ)*w)

theorem walls_mem {G : ℕ} {w U x : ℚ} (hw : 0 < w) (hg : (G:ℚ)*w = U)
    (hx : x ≤ U) (hn : ∃ n : ℕ, (n:ℚ)*w = x) : x ∈ walls G w ∨ x = U := by
  obtain ⟨n,rfl⟩ := hn
  rcases hx.eq_or_lt with he|hl
  · exact .inr he
  rw [← hg] at hl
  have h : n < G := by exact_mod_cast lt_of_mul_lt_mul_right hl hw.le
  exact .inl (mem_image_of_mem _ (mem_range.mpr h))

theorem Frame.exists [Fintype ι] (p : Params) (hy : X.Fits y H) (hx : X.peak = 1)
    (hu : H ≤ (p.U:ℝ)) : Nonempty (Frame X p y H) := by
  let U := (1+p.b)*snap X H
  have hb : 1 ≤ 1+p.b := le_add_of_nonneg_right p.bp.le
  have h1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le hb (snap_one hy hx)
  have hc : (U:ℝ) ≤ (1+p.b)*H := by
    have hh := mul_le_mul_of_nonneg_left (snap_le X hy.nonneg)
      (by exact_mod_cast (show 0 ≤ (1:ℚ)+p.b by linarith) : 0 ≤ ((1+p.b:ℚ):ℝ))
    simpa [U] using hh
  have hl : U ≤ 2*p.U := by
    have hs : snap X H ≤ (p.U:ℚ) := by exact_mod_cast (snap_le X hy.nonneg).trans hu
    exact mul_le_mul (by linarith [p.b1]) hs (snap_nonneg X H) (by norm_num)
  let w := U / p.G
  have hg : (0:ℚ) < p.G := Nat.cast_pos.mpr p.Gp
  have hw : 0 < w := div_pos (by linarith) hg
  have he : (p.G:ℚ)*w = U := mul_div_cancel₀ _ hg.ne'
  have hw' : 2*w ≤ p.b*p.η := by
    have hG : 4*(p.U:ℚ) ≤ p.G*(p.b*p.η) :=
      (div_le_iff₀ (mul_pos p.bp p.ηp)).mp (Nat.le_ceil _)
    apply le_of_mul_le_mul_left _ hg
    linarith
  let z (x : ℝ) := (1+p.b)*snap X x
  let f (i : ι) := reserve p w (z (y i)) (X.height i)
  have hzp (x : ℝ) : 0 ≤ z x :=
    mul_nonneg (by linarith) (snap_nonneg _ _)
  have spec (i : ι) := reserve_spec hw hw' (hzp (y i)) (X.pos i)
  have hzs (i : ι) (x : ℝ) (hh : y i + X.height i ≤ x) : (f i).2 ≤ z x := by
    apply (spec i).2.1.trans
    unfold z
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (snap_sep hy i x hh) (by linarith)
  have sep (i j : ι) (h : y i + X.height i ≤ y j) : (f i).2 ≤ (f j).1 :=
    (hzs i _ h).trans (spec j).1
  have hs (i : ι) : Contains (0,U) (f i) :=
    ⟨(hzp _).trans (spec i).1,hzs i H (hy.top i)⟩
  have hp (i : ι) : Proper (f i) := sub_pos.mp ((X.pos i).trans_le (spec i).2.2.1)
  have same (i j : ι) (he : position X y i = position X y j) : f i = f j := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    rw [h1] at h2
    have h3 : X.height i = X.height j := by exact_mod_cast add_left_cancel h2
    simp [f,h1,h3]
  refine ⟨⟨⟨f,fun i => (spec i).2.2.1,fun i => (spec i).2.2.2,
    fun i j hn hm => (hy.sep i j hn hm).imp (sep i j) (sep j i)⟩,
    U,h1,hc,hs,walls p.G w,card_image_le.trans (card_range _).le,?_,?_⟩⟩
  · intro i hi x he'
    apply walls_mem hw he
    · rcases he' with rfl|rfl
      · exact le_trans (le_of_lt (hp i)) (hs i).2
      exact (hs i).2
    rcases he' with rfl|rfl
    · simp only [f,reserve,ite_eq_right hi.not_ge]
      exact ⟨_,rfl⟩
    simp only [f,reserve,ite_eq_right hi.not_ge]
    refine ⟨⌈z (y i) / w⌉₊ + ⌈X.height i / w⌉₊,?_⟩
    rw [Nat.cast_add,add_mul]
    rfl
  intro A h
  refine ⟨?_,preserved_depth h same sep⟩
  intro I hI
  obtain ⟨i,_,rfl⟩ := mem_image.mp hI
  exact ⟨(hs i).1,hp i,(hs i).2⟩

end
end DSA.Project
