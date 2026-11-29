import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! An open continuant interval determines the actual finite-or-infinite
regular continued fraction through its specified last digit. -/
namespace PrefixCylinder

open GenContFract
noncomputable section

def value : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: ds, t => (a : ℝ) + (value ds t)⁻¹

structure Coeffs where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def coeffs : List ℕ → Coeffs
  | [] => ⟨1, 0, 0, 1⟩
  | n :: ns =>
    let m := coeffs ns
    ⟨n*m.a + m.c, n*m.b + m.d, m.a, m.b⟩

def top (m : Coeffs) (t : ℝ) := m.a*t + m.b
def bot (m : Coeffs) (t : ℝ) := m.c*t + m.d

theorem representation (ds : List ℕ) {t : ℝ} (ht : 0<t) :
    0 < top (coeffs ds) t ∧ 0 < bot (coeffs ds) t ∧
    value ds t = top (coeffs ds) t / bot (coeffs ds) t := by
  induction ds with
  | nil => simpa [top,bot,coeffs,value] using ht
  | cons n ns ih =>
    obtain ⟨hp,hq,he⟩ := ih
    have formula : top (coeffs (n::ns)) t = n*top (coeffs ns) t + bot (coeffs ns) t := by
      simp [coeffs,top,bot]; ring
    rw [formula]
    change 0 < (n:ℝ) * _ + _ ∧ 0 < top (coeffs ns) t ∧
      (n:ℝ) + (value ns t)⁻¹ = _ / top (coeffs ns) t
    refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hp.le) hq,hp,?_⟩
    rw [he, inv_div, add_div' _ _ _ hp.ne']

theorem greater_one (ns : List ℕ) {t : ℝ} (ht : 1<t)
    (hs : ∀ n ∈ ns, 0<n) : 1 < value ns t := by
  cases ns with
  | nil => exact ht
  | cons n ns =>
    have hn : 1≤(n:ℝ) := by exact_mod_cast hs n (by simp)
    have hp : 0 < value ns t := by
      obtain ⟨h,k,e⟩ := representation ns (by linarith : 0<t)
      rw [e]; positivity
    exact (lt_add_of_pos_right _ (inv_pos.mpr hp)).trans_le' hn

theorem read_prefix {ds : List ℕ} {t : ℝ} (ht : 1<t)
    (hs : ∀ n ∈ ds.tail, 0<n) (i : ℕ) (hi : i<ds.length) :
    ∃ p : IntFractPair ℝ, IntFractPair.stream (value ds t) i = some p ∧
      p.b = (ds[i] : ℤ) := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons a ds ih =>
    have htail : ∀ n ∈ ds, 0<n := hs
    have hy := greater_one ds ht htail
    have hy0 : 0 < (value ds t)⁻¹ := inv_pos.mpr (by linarith)
    have hy1 : (value ds t)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hy
    have hf : ⌊value (a::ds) t⌋ = (a:ℤ) := by
      apply Int.floor_eq_iff.mpr
      simp only [value, Int.cast_natCast]
      constructor <;> linarith
    have hfr : Int.fract (value (a::ds) t) = (value ds t)⁻¹ := by
      rw [Int.fract, hf]; simp [value]
    cases i with
    | zero => exact ⟨_,IntFractPair.stream_zero _,hf⟩
    | succ j =>
      rw [IntFractPair.stream_succ (hfr ▸ hy0.ne') j, hfr, inv_inv]
      exact ih (fun n hn => htail n (List.mem_of_mem_tail hn)) j (by simpa using hi)

theorem tail_of_between (ds : List ℕ) (x : ℝ) (m := coeffs ds)
    (hm : m = coeffs ds := by rfl)
    (hc : 0 < m.c) (hcd : 0 < m.c+m.d)
    (hx : (m.a/m.c < x ∧ x < (m.a+m.b)/(m.c+m.d)) ∨
          ((m.a+m.b)/(m.c+m.d) < x ∧ x < m.a/m.c)) :
    ∃ t : ℝ, 1<t ∧ x = value ds t := by
  let d := x*m.c-m.a
  let n := m.a+m.b-x*(m.c+m.d)
  have signs : (0<d ∧ 0<n) ∨ (d<0 ∧ n<0) := by
    rcases hx with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨sub_pos.mpr ((div_lt_iff₀ hc).mp h),
                    sub_pos.mpr ((lt_div_iff₀ hcd).mp k)⟩
    · exact Or.inr ⟨sub_neg.mpr ((lt_div_iff₀ hc).mp k),
                    sub_neg.mpr ((div_lt_iff₀ hcd).mp h)⟩
  have hn : 0<n/d := signs.elim (fun s => div_pos s.2 s.1) (fun s => div_pos_of_neg_of_neg s.2 s.1)
  have hd : d≠0 := signs.elim (fun s => s.1.ne') (fun s => s.1.ne)
  let t := 1+n/d
  have ht : 1<t := by dsimp [t]; linarith
  refine ⟨t,ht,?_⟩
  obtain ⟨_,hp,he⟩ := representation ds (by linarith : 0<t)
  rw [he, eq_div_iff hp.ne', ←hm]
  have h : (t-1)*d=n := by simp [t, hd]
  dsimp [d,n] at h
  dsimp [top,bot]
  linarith only [show x*(m.c*t+m.d)-(m.a*t+m.b) =
    (t-1)*(x*m.c-m.a)-(m.a+m.b-x*(m.c+m.d)) by ring,h]

theorem partial_quotient_of_between {ds : List ℕ} {x : ℝ}
    (hs : ∀ n ∈ ds.tail, 0 < n)
    (hc : 0 < (coeffs ds).c) (hcd : 0 < (coeffs ds).c + (coeffs ds).d)
    (hx : ((coeffs ds).a/(coeffs ds).c < x ∧
            x < ((coeffs ds).a+(coeffs ds).b)/((coeffs ds).c+(coeffs ds).d)) ∨
          (((coeffs ds).a+(coeffs ds).b)/((coeffs ds).c+(coeffs ds).d) < x ∧
            x < (coeffs ds).a/(coeffs ds).c))
    (j : ℕ) (hj : j+1 < ds.length) :
    (GenContFract.of x).s.get? j = some ⟨1, (ds[j+1] : ℝ)⟩ := by
  obtain ⟨t,ht,rfl⟩ := tail_of_between ds x _ rfl hc hcd hx
  obtain ⟨p,hp,hv⟩ := read_prefix ht hs (j+1) hj
  simpa only [hv, Int.cast_natCast] using
    GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hp

#print axioms partial_quotient_of_between
#print axioms read_prefix
#print axioms tail_of_between
end
end PrefixCylinder
