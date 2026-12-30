/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRepair

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

/-! A merge on 2^(k+1) consecutive entries can be performed by
starting with stride 2^k and halving it until the stride is one.
The intermediate invariant treats the residue classes separately. -/

inductive Ladder (v : α → ℚ) (b : ℕ) : ℕ → ℕ → (ℕ → α) → (ℕ → α) → Prop where
  | start {d : ℕ} {x y : ℕ → α} (h : ∀ r < d, Pairs v (b+r) d 1 x y) : Ladder v b d 0 x y
  | step {d k : ℕ} {x y z : ℕ → α} (h : Ladder v b (2*d) k x y)
      (g : ∀ r < d, Repair v (b+r) d (2^(k+1)) y z) : Ladder v b d (k+1) x z

theorem Ladder.merge (h : Ladder v b d k x y) {r : ℕ} (hr : r < d) :
    lane y (b+r) d (2^k*2) =
      Network.merge v k (lane x (b+r) d (2^k)) (lane x (b+r+2^k*d) d (2^k)) := by
  induction h generalizing r with
  | @start d x y h =>
    simpa [Network.merge,Network.layer,lane] using (h r hr).layer
  | @step d k x y z h g ih =>
    rw [(g r hr).result (by positivity),Network.merge,pow_succ,lane_split,lane_split]
    have h₀ := ih (r := r) (by omega)
    have h₁ := ih (r := r+d) (by omega)
    rw [show b+(r+d) = b+r+d by omega] at h₁
    rw [h₀,h₁]
    simp only [show b+r+d+2^k*2*d = b+r+2^k*2*d+d by ring,
      show 2^k*(2*d) = 2^k*2*d by ring]

def Ascending (v : α → ℚ) (b n : ℕ) (x : ℕ → α) :=
  ordered v (lane x b 1 n)

theorem Ladder.ordered (h : Ladder v b 1 k x y)
    (hl : Ascending v b (2^k) x) (hr : Ascending v (b+2^k) (2^k) x) :
    Ascending v b (2^(k+1)) y ∧
    (lane y b 1 (2^(k+1))).Perm (lane x b 1 (2^(k+1))) := by
  have he := h.merge (r := 0) (by decide)
  simp only [Nat.add_zero,Nat.mul_one] at he
  unfold Ascending
  rw [pow_succ,he]
  refine ⟨merge_order hl hr (by simp) (by simp),?_⟩
  apply (merge_perm ..).trans
  rw [mul_two,lane_add x b 1 (2^k) (2^k),Nat.mul_one]

/-- At each pass all the blocks have the same size, twice the
size of a block in the preceding pass. -/
inductive Passes (v : α → ℚ) (n : ℕ) : ℕ → (ℕ → α) → (ℕ → α) → Prop where
  | start (x : ℕ → α) : Passes v n 0 x x
  | step {k : ℕ} {x y z : ℕ → α} (h : Passes v n k x y)
      (g : ∀ i, (i+1)*2^(k+1) ≤ n → Ladder v (i*2^(k+1)) 1 k y z) :
      Passes v n (k+1) x z

theorem Passes.blocks {n : ℕ} (h : Passes v n k x y) {i : ℕ} (hi : (i+1)*2^k ≤ n) :
    Ascending v (i*2^k) (2^k) y ∧
    (lane y (i*2^k) 1 (2^k)).Perm (lane x (i*2^k) 1 (2^k)) := by
  induction h generalizing i with
  | start => simp [Ascending,ordered,lane]
  | @step k x y z h g ih =>
    have ha : (i*2+1)*2^k ≤ n := by
      rw [pow_succ,add_mul,one_mul,mul_comm (2^k),← mul_assoc] at hi
      rw [add_mul,one_mul]
      omega
    have hb : (i*2+1+1)*2^k ≤ n := by
      convert hi using 1
      ring
    obtain ⟨hl,pl⟩ := ih ha
    obtain ⟨hr,pr⟩ := ih hb
    rw [show i*2*2^k = i*2^(k+1) by ring] at hl pl
    rw [show (i*2+1)*2^k = i*2^(k+1)+2^k by ring] at hr pr
    obtain ⟨ho,hp⟩ := (g i hi).ordered hl hr
    refine ⟨ho,hp.trans ?_⟩
    have he (f : ℕ → α) : lane f (i*2^(k+1)) 1 (2^(k+1)) =
        lane f (i*2^(k+1)) 1 (2^k) ++ lane f (i*2^(k+1)+2^k) 1 (2^k) := by
      simpa only [Nat.mul_one,← mul_two,← pow_succ] using lane_add f (i*2^(k+1)) 1 (2^k) (2^k)
    rw [he,he]
    exact pl.append pr

end DSA.RAM.Network
