import Mathlib

set_option autoImplicit false

namespace EvenChord
abbrev Point := ℤ × ℤ

def InWindow (h : ℤ) (v : Point) : Prop :=
  -1 ≤ v.1 ∧ v.1 ≤ 2*h+1 ∧ (v.2=0 ∨ v.2=1)

/-- The three route lengths in the window with chord (0,0)--(2h,0). -/
def distance (h : ℤ) (u v : Point) : ℤ :=
  min (|u.1-v.1| + |u.2-v.2|)
    (min (|u.1| + u.2 + 1 + |2*h-v.1| + v.2)
         (|u.1-2*h| + u.2 + 1 + |v.1| + v.2))

def Collision (h : ℤ) (p q : Point) : Prop :=
  ∃ u v : Point, InWindow h u ∧ InWindow h v ∧ u≠v ∧
    distance h p u=distance h p v ∧ distance h q u=distance h q v

set_option maxHeartbeats 2000000

private theorem collision_0_0_3 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : 0 ≤ p) :
    distance h (p,0) ((-1), 0) = distance h (p,0) (0, 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_0_12 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h-1) :
    distance h (p,0) ((-1), 0) = distance h (p,0) ((2*h-1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_0_15 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h) :
    distance h (p,0) ((-1), 0) = distance h (p,0) ((2*h), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_0_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h) :
    distance h (p,0) ((-1), 0) = distance h (p,0) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_2_4 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h+1) :
    distance h (p,0) (0, 0) = distance h (p,0) (1, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_3_4 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : h+2 ≤ p ∨ p ≤ 0) :
    distance h (p,0) (0, 1) = distance h (p,0) (1, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_3_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h) :
    distance h (p,0) (0, 1) = distance h (p,0) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_7_8 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p < h) :
    distance h (p,0) ((h-1), 1) = distance h (p,0) (h, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_8_11 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : h < p) :
    distance h (p,0) (h, 0) = distance h (p,0) ((h+1), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_12_15 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p ≤ h-2 ∨ 2*h ≤ p) :
    distance h (p,0) ((2*h-1), 0) = distance h (p,0) ((2*h), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_0_15_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p ≤ 2*h) :
    distance h (p,0) ((2*h), 1) = distance h (p,0) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_0_3 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : h+2 ≤ p ∨ p = -1) :
    distance h (p,1) ((-1), 0) = distance h (p,1) (0, 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_0_4 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : h+2 ≤ p ∨ p = 0) :
    distance h (p,1) ((-1), 0) = distance h (p,1) (1, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_0_12 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h-1) :
    distance h (p,1) ((-1), 0) = distance h (p,1) ((2*h-1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_0_15 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h-1) :
    distance h (p,1) ((-1), 0) = distance h (p,1) ((2*h), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_0_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h) :
    distance h (p,1) ((-1), 0) = distance h (p,1) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_2_4 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h+1) :
    distance h (p,1) (0, 0) = distance h (p,1) (1, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_3_4 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : 0 < p) :
    distance h (p,1) (0, 1) = distance h (p,1) (1, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_3_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p = h+1) :
    distance h (p,1) (0, 1) = distance h (p,1) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_7_8 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : h ≤ p) :
    distance h (p,1) ((h-1), 1) = distance h (p,1) (h, 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_8_11 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p ≤ h) :
    distance h (p,1) (h, 0) = distance h (p,1) ((h+1), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_12_15 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p < 2*h) :
    distance h (p,1) ((2*h-1), 0) = distance h (p,1) ((2*h), 1) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem collision_1_15_16 (h p : ℤ) (_hh : 5 ≤ h) (_lo : -1 ≤ p) (_hi : p ≤ 2*h+1)
    (_domain : p ≤ h-2 ∨ p = 2*h+1) :
    distance h (p,1) ((2*h), 1) = distance h (p,1) ((2*h+1), 0) := by
  simp only [distance, abs_eq_max_neg]
  omega

private theorem ordered_0_0 (h p q : ℤ) (hh : 5 ≤ h)
    (pl : -1 ≤ p) (pr : p ≤ 2*h+1) (ql : -1 ≤ q) (qr : q ≤ 2*h+1)
    (_pq : p ≤ q) : Collision h (p,0) (q,0) := by
  have cover : ((0 ≤ p) ∧ (0 ≤ q)) ∨
      ((p ≤ 2*h) ∧ (q ≤ 2*h)) ∨
      ((h+2 ≤ p ∨ p ≤ 0) ∧ (h+2 ≤ q ∨ q ≤ 0)) := by omega
  rcases cover with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · refine ⟨((-1), 0), (0, 1), ?_, ?_, ?_, collision_0_0_3 h p hh pl pr hp, collision_0_0_3 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((2*h), 1), ((2*h+1), 0), ?_, ?_, ?_, collision_0_15_16 h p hh pl pr hp, collision_0_15_16 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(0, 1), (1, 0), ?_, ?_, ?_, collision_0_3_4 h p hh pl pr hp, collision_0_3_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega

private theorem ordered_0_1 (h p q : ℤ) (hh : 5 ≤ h)
    (pl : -1 ≤ p) (pr : p ≤ 2*h+1) (ql : -1 ≤ q) (qr : q ≤ 2*h+1)
    (_pq : p ≤ q) : Collision h (p,0) (q,1) := by
  have cover : ((0 ≤ p) ∧ (h+2 ≤ q ∨ q = -1)) ∨
      ((p ≤ h-2 ∨ 2*h ≤ p) ∧ (q < 2*h)) ∨
      ((p < h) ∧ (h ≤ q)) ∨
      ((p = h-1) ∧ (q = h-1)) ∨
      ((p = h) ∧ (q = h)) ∨
      ((p = h+1) ∧ (q = h+1)) ∨
      ((p = h) ∧ (q = h+1)) := by omega
  rcases cover with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · refine ⟨((-1), 0), (0, 1), ?_, ?_, ?_, collision_0_0_3 h p hh pl pr hp, collision_1_0_3 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((2*h-1), 0), ((2*h), 1), ?_, ?_, ?_, collision_0_12_15 h p hh pl pr hp, collision_1_12_15 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((h-1), 1), (h, 0), ?_, ?_, ?_, collision_0_7_8 h p hh pl pr hp, collision_1_7_8 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), ((2*h-1), 0), ?_, ?_, ?_, collision_0_0_12 h p hh pl pr hp, collision_1_0_12 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), ((2*h+1), 0), ?_, ?_, ?_, collision_0_0_16 h p hh pl pr hp, collision_1_0_16 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(0, 0), (1, 0), ?_, ?_, ?_, collision_0_2_4 h p hh pl pr hp, collision_1_2_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(0, 1), ((2*h+1), 0), ?_, ?_, ?_, collision_0_3_16 h p hh pl pr hp, collision_1_3_16 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega

private theorem ordered_1_0 (h p q : ℤ) (hh : 5 ≤ h)
    (pl : -1 ≤ p) (pr : p ≤ 2*h+1) (ql : -1 ≤ q) (qr : q ≤ 2*h+1)
    (_pq : p ≤ q) : Collision h (p,1) (q,0) := by
  have cover : ((p ≤ h-2 ∨ p = 2*h+1) ∧ (q ≤ 2*h)) ∨
      ((0 < p) ∧ (h+2 ≤ q ∨ q ≤ 0)) ∨
      ((p ≤ h) ∧ (h < q)) ∨
      ((p = h-1) ∧ (q = h-1)) ∨
      ((p = h-1) ∧ (q = h)) ∨
      ((p = h) ∧ (q = h)) ∨
      ((p = h+1) ∧ (q = h+1)) := by omega
  rcases cover with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · refine ⟨((2*h), 1), ((2*h+1), 0), ?_, ?_, ?_, collision_1_15_16 h p hh pl pr hp, collision_0_15_16 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(0, 1), (1, 0), ?_, ?_, ?_, collision_1_3_4 h p hh pl pr hp, collision_0_3_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(h, 0), ((h+1), 1), ?_, ?_, ?_, collision_1_8_11 h p hh pl pr hp, collision_0_8_11 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), ((2*h-1), 0), ?_, ?_, ?_, collision_1_0_12 h p hh pl pr hp, collision_0_0_12 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), ((2*h), 1), ?_, ?_, ?_, collision_1_0_15 h p hh pl pr hp, collision_0_0_15 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), ((2*h+1), 0), ?_, ?_, ?_, collision_1_0_16 h p hh pl pr hp, collision_0_0_16 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨(0, 0), (1, 0), ?_, ?_, ?_, collision_1_2_4 h p hh pl pr hp, collision_0_2_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega

private theorem ordered_1_1 (h p q : ℤ) (hh : 5 ≤ h)
    (pl : -1 ≤ p) (pr : p ≤ 2*h+1) (ql : -1 ≤ q) (qr : q ≤ 2*h+1)
    (_pq : p ≤ q) : Collision h (p,1) (q,1) := by
  have cover : ((0 < p) ∧ (0 < q)) ∨
      ((p < 2*h) ∧ (q < 2*h)) ∨
      ((h+2 ≤ p ∨ p = -1) ∧ (h+2 ≤ q ∨ q = -1)) ∨
      ((h+2 ≤ p ∨ p = 0) ∧ (h+2 ≤ q ∨ q = 0)) := by omega
  rcases cover with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
  · refine ⟨(0, 1), (1, 0), ?_, ?_, ?_, collision_1_3_4 h p hh pl pr hp, collision_1_3_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((2*h-1), 0), ((2*h), 1), ?_, ?_, ?_, collision_1_12_15 h p hh pl pr hp, collision_1_12_15 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), (0, 1), ?_, ?_, ?_, collision_1_0_3 h p hh pl pr hp, collision_1_0_3 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega
  · refine ⟨((-1), 0), (1, 0), ?_, ?_, ?_, collision_1_0_4 h p hh pl pr hp, collision_1_0_4 h q hh ql qr hq⟩
    · unfold InWindow; dsimp; omega
    · unfold InWindow; dsimp; omega
    · intro he; have hcol := congrArg Prod.fst he; dsimp at hcol; omega

private theorem ordered (h : ℤ) (hh : 5 ≤ h) (p q : Point) (hp : InWindow h p)
    (hq : InWindow h q) (pq : p.1 ≤ q.1) : Collision h p q := by
  obtain ⟨p,r⟩ := p
  obtain ⟨q,s⟩ := q
  obtain ⟨pl,pr,(rfl|rfl)⟩ := hp
  all_goals obtain ⟨ql,qr,(rfl|rfl)⟩ := hq
  · exact ordered_0_0 h p q hh pl pr ql qr pq
  · exact ordered_0_1 h p q hh pl pr ql qr pq
  · exact ordered_1_0 h p q hh pl pr ql qr pq
  · exact ordered_1_1 h p q hh pl pr ql qr pq

theorem collision_of_even_span (h : ℤ) (hh : 5 ≤ h) (p q : Point)
    (hp : InWindow h p) (hq : InWindow h q) : Collision h p q := by
  rcases le_total p.1 q.1 with hle|hle
  · exact ordered h hh p q hp hq hle
  · obtain ⟨u,v,hu,hv,hne,eq₁,eq₂⟩ := ordered h hh q p hq hp hle
    exact ⟨u,v,hu,hv,hne,eq₂,eq₁⟩

#print axioms collision_of_even_span
end EvenChord
