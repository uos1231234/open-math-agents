import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Translate the interval to a range and apply Roth's theorem at density 1/16. -/

open Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2 := by
  classical
  refine ⟨cornersTheoremBound ((1 / 16 : ℝ) / 3), ?_⟩
  intro n k hk s hs hsize
  let A := s.image (fun x => x - (n + 1))
  have hmem (x : ℕ) : x ∈ A ↔ n + 1 + x ∈ s := by
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hy' := (mem_Ioc.mp (hs hy)).1
      simpa [show n + 1 + (y - (n + 1)) = y by omega] using hy
    · intro hx
      exact mem_image.mpr ⟨_, hx, by omega⟩
  have hr : A ⊆ range (16 * k) := by
    intro x hx
    have hh := (mem_Ioc.mp (hs ((hmem x).mp hx))).2
    exact mem_range.mpr (by omega)
  have hc : A.card = s.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have hx' := (mem_Ioc.mp (hs hx)).1
    have hy' := (mem_Ioc.mp (hs hy)).1
    change x - (n + 1) = y - (n + 1) at he
    omega
  have hd : (1 / 16 : ℝ) * (16 * k : ℕ) ≤ A.card := by
    rw [hc]
    push_cast
    linarith [show (k : ℝ) ≤ s.card by exact_mod_cast hsize.le]
  have h := roth_3ap_theorem_nat (1 / 16 : ℝ) (by norm_num)
    (show cornersTheoremBound ((1 / 16 : ℝ) / 3) ≤ 16 * k by omega) A hr hd
  rw [threeAPFree_iff_eq_right] at h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc', habc, hne⟩ := h
  have ha' := (hmem a).mp ha
  have hb' := (hmem b).mp hb
  have hc'' := (hmem c).mp hc'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨n + 1 + a, b - a, by omega, ha', ?_, ?_⟩
    · convert hb' using 1
      omega
    · convert hc'' using 1
      omega
  · refine ⟨n + 1 + c, b - c, by omega, hc'', ?_, ?_⟩
    · convert hb' using 1
      omega
    · convert ha' using 1
      omega
