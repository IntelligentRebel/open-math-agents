import EvenWindow
import OMAStatements.S_arxiv_2010_11023

set_option autoImplicit false

namespace EvenChord
open OMA.S_arxiv_2010_11023

def clamp (h p : ℤ) := max (-1) (min (2*h+1) p)

private theorem abs_clamp (h p s : ℤ) (_hh : 5≤h) (_lo : -1 ≤ s) (_hi : s ≤ 2*h+1) :
    |p-s| = |p-clamp h p|+|clamp h p-s| := by
  simp only [clamp,abs_eq_max_neg]
  omega

theorem distance_clamp (h : ℤ) (hh : 5 ≤ h) (p r : ℤ) (v : Point) (hv : InWindow h v) :
    distance h (p,r) v = |p-clamp h p| + distance h (clamp h p,r) v := by
  obtain ⟨vl,vu,_⟩ := hv
  have center := abs_clamp h p 0 hh (by omega) (by omega)
  simp only [sub_zero] at center
  have right := abs_clamp h p (2*h) hh (by omega) (by omega)
  unfold distance
  dsimp
  rw [abs_clamp h p v.1 hh vl vu, center, right]
  omega

theorem collision_with_tails (h : ℤ) (hh : 5≤h) (p q : Point)
    (rp : p.2=0 ∨ p.2=1) (rq : q.2=0 ∨ q.2=1) : Collision h p q := by
  have bound (t : ℤ) : -1 ≤ clamp h t ∧ clamp h t ≤ 2*h+1 := by unfold clamp; omega
  obtain ⟨u,v,hu,hv,huv,ap,aq⟩ := collision_of_even_span h hh
    (clamp h p.1,p.2) (clamp h q.1,q.2)
    ⟨(bound _).1,(bound _).2,rp⟩ ⟨(bound _).1,(bound _).2,rq⟩
  refine ⟨u,v,hu,hv,huv,?_,?_⟩
  · exact (distance_clamp h hh p.1 p.2 u hu).trans ((congrArg _ ap).trans (distance_clamp h hh p.1 p.2 v hv).symm)
  · exact (distance_clamp h hh q.1 q.2 u hu).trans ((congrArg _ aq).trans (distance_clamp h hh q.1 q.2 v hv).symm)

private theorem cast_gap (n m : ℕ) : (Nat.dist n m : ℤ) = |(n:ℤ)-m| := by
  simp only [Nat.dist,abs_eq_max_neg]
  omega

def relative {n : ℕ} (a : ℕ) (p : Vertex 2 n) : Point := (p.1.val-a, p.2.val)

private theorem row_options {n : ℕ} (v : Vertex 2 n) : (v.2.val:ℤ)=0 ∨ (v.2.val:ℤ)=1 := by
  have := v.2.isLt
  omega

private theorem official_distance {n h : ℕ} (e f p v : Vertex 2 n)
    (er : e.2.val=0) (fr : f.2.val=0) (span : f.1.val=e.1.val+2*h) :
    (augmentedDistance e f p v : ℤ) = distance h (relative e.1.val p) (relative e.1.val v) := by
  simp only [augmentedDistance,gridDistance,xGap,yGap,Nat.cast_min,Nat.cast_add,
    Nat.cast_one,cast_gap,relative,distance,er,fr,span]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,sub_zero,zero_sub,abs_neg,Int.abs_natCast]
  congr 2 <;> ring_nf
  simp only [abs_eq_max_neg]
  omega

private theorem augmented_symm {m n : ℕ} (e f p v : Vertex m n) :
    augmentedDistance e f p v = augmentedDistance e f v p := by
  have g (a b : Vertex m n) : gridDistance a b = gridDistance b a := by
    simp only [gridDistance,xGap,yGap]
    rw [Nat.dist_comm a.1.val b.1.val,Nat.dist_comm a.2.val b.2.val]
  unfold augmentedDistance
  rw [g p v,g p e,g f v,g p f,g e v]
  omega

private theorem lift_point {n h : ℕ} (a : ℕ) (ha : 0<a) (hn : a+2*h+1<n)
    (u : Point) (hu : InWindow h u) : ∃ v : Vertex 2 n, relative a v=u := by
  obtain ⟨x,y⟩ := u
  obtain ⟨l,r,hy⟩ := hu
  change -1≤x at l
  change x≤2*(h:ℤ)+1 at r
  change y=0 ∨ y=1 at hy
  have hx : 0 ≤ (a:ℤ)+x := by omega
  let v : Vertex 2 n := (⟨((a:ℤ)+x).toNat,by omega⟩,⟨y.toNat,by omega⟩)
  refine ⟨v,?_⟩
  simp only [relative,v,Prod.mk.injEq]
  constructor <;> omega

/-- Uniform two-landmark obstruction with the upstream distance on the full ladder. -/
theorem official_even_collision {n h : ℕ} (hh : 5≤h) (e f : Vertex 2 n)
    (er : e.2.val=0) (fr : f.2.val=0) (span : f.1.val=e.1.val+2*h)
    (left : 0<e.1.val) (right : f.1.val+1<n) (p q : Vertex 2 n) :
    ∃ u v : Vertex 2 n, u≠v ∧ augmentedDistance e f u p=augmentedDistance e f v p ∧
         augmentedDistance e f u q=augmentedDistance e f v q := by
  obtain ⟨u,v,hu,hv,ne,hp,hq⟩ := collision_with_tails h (by exact_mod_cast hh)
    (relative e.1.val p) (relative e.1.val q) (row_options p) (row_options q)
  obtain ⟨U,hu'⟩ := lift_point (n:=n) (h:=h) e.1.val left (by omega) u hu
  obtain ⟨V,hv'⟩ := lift_point (n:=n) (h:=h) e.1.val left (by omega) v hv
  have agree (w : Vertex 2 n) (H : distance h (relative e.1.val w) u = distance h (relative e.1.val w) v) :
      augmentedDistance e f U w=augmentedDistance e f V w := by
    rw [augmented_symm e f U w,augmented_symm e f V w]
    have l := official_distance e f w U er fr span
    have r := official_distance e f w V er fr span
    rw [hu'] at l
    rw [hv'] at r
    omega
  exact ⟨U,V,fun eq => ne (hu'.symm.trans ((congrArg _ eq).trans hv')),agree p hp,agree q hq⟩

private theorem three_of_collisions {n : ℕ} (e f : Vertex 2 n)
    (coll : ∀ p q : Vertex 2 n, ∃ u v : Vertex 2 n, u≠v ∧
      augmentedDistance e f u p=augmentedDistance e f v p ∧
      augmentedDistance e f u q=augmentedDistance e f v q)
    (S : Finset (Vertex 2 n)) (res : Resolves e f S) : 3 ≤ S.card := by
  by_contra! hcard
  have pair : ∃ p q : Vertex 2 n, S ⊆ {p,q} := by
    have cuts : S.card=0 ∨ S.card=1 ∨ S.card=2 := by omega
    rcases cuts with empty | one | two
    · have es := Finset.card_eq_zero.mp empty
      exact ⟨e,e,by simp [es]⟩
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨p,p,by simp⟩
    · obtain ⟨p,q,_,rfl⟩ := Finset.card_eq_two.mp two
      exact ⟨p,q,Finset.Subset.rfl⟩
  obtain ⟨p,q,sub⟩ := pair
  obtain ⟨u,v,uv,pu,pv⟩ := coll p q
  obtain ⟨w,hw,dist_ne⟩ := res u v uv
  have mem := sub hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact dist_ne pu
  · exact dist_ne pv

private def flip {n : ℕ} (v : Vertex 2 n) : Vertex 2 n :=
  (v.1, ⟨1 - v.2.val, by omega⟩)

private theorem flip_flip {n : ℕ} (v : Vertex 2 n) : flip (flip v) = v := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change 1-(1-v.2.val)=v.2.val
    have := v.2.isLt
    omega

private theorem flip_distance {n : ℕ} (e f u v : Vertex 2 n) :
    augmentedDistance (flip e) (flip f) (flip u) (flip v)=augmentedDistance e f u v := by
  have g (a b : Vertex 2 n) : gridDistance (flip a) (flip b)=gridDistance a b := by
    have := a.2.isLt
    have := b.2.isLt
    simp only [gridDistance, xGap, yGap, flip, Nat.dist]
    omega
  simp only [augmentedDistance,g]

private theorem edge_swap {n : ℕ} (e f u v : Vertex 2 n) :
    augmentedDistance f e u v=augmentedDistance e f u v := by
  unfold augmentedDistance
  omega

private theorem sorted_collision {n h : ℕ} (hh : 5 ≤ h) (e f : Vertex 2 n)
    (row : e.2=f.2) (span : f.1.val=e.1.val+2*h)
    (left : 0<e.1.val) (right : f.1.val+1<n) (p q : Vertex 2 n) :
    ∃ u v : Vertex 2 n, u≠v ∧ augmentedDistance e f u p=augmentedDistance e f v p ∧
         augmentedDistance e f u q=augmentedDistance e f v q := by
  by_cases zero : e.2.val=0
  · exact official_even_collision hh e f zero (row ▸ zero) span left right p q
  · have er : (flip e).2.val=0 := by change 1-e.2.val=0; omega
    have fr : (flip f).2.val=0 := by change 1-f.2.val=0; rw [←row]; exact er
    obtain ⟨u,v,ne,pu,qu⟩ := official_even_collision hh (flip e) (flip f) er fr span left right (flip p) (flip q)
    refine ⟨flip u,flip v,fun eq => ne ?_,?_,?_⟩
    · simpa only [flip_flip] using congrArg flip eq
    · rw [←flip_distance e f (flip u) p,←flip_distance e f (flip v) p,flip_flip,flip_flip]
      exact pu
    · rw [←flip_distance e f (flip u) q,←flip_distance e f (flip v) q,flip_flip,flip_flip]
      exact qu

/-- Every resolving set has at least three vertices for any noncorner
same-row chord of even column gap at least ten, with either endpoint order. -/
theorem resolving_set_lower {n h : ℕ} (hh : 5≤h) (e f : Vertex 2 n)
    (row : e.2=f.2) (span : xGap e f=2*h)
    (interior_e : ¬IsCorner e) (interior_f : ¬IsCorner f)
    (S : Finset (Vertex 2 n)) (res : Resolves e f S) : 3 ≤ S.card := by
  have inside (v : Vertex 2 n) (nv : ¬IsCorner v) :
      0<v.1.val ∧ v.1.val+1<n := by
    have rb := v.2.isLt
    have cb := v.1.isLt
    change ¬ ((v.1.val=0 ∨ v.1.val+1=n) ∧ (v.2.val=0 ∨ v.2.val+1=2)) at nv
    omega
  have ie := inside e interior_e
  have fi := inside f interior_f
  simp only [xGap,Nat.dist] at span
  apply three_of_collisions e f _ S res
  intro p q
  by_cases hle : e.1.val ≤ f.1.val
  · exact sorted_collision hh e f row (by omega) ie.1 fi.2 p q
  · obtain ⟨u,v,ne,hp,hq⟩ := sorted_collision hh f e row.symm (by omega) fi.1 ie.2 p q
    exact ⟨u,v,ne,by simpa only [edge_swap e f] using hp,by simpa only [edge_swap e f] using hq⟩

#check @resolving_set_lower
#print axioms resolving_set_lower
#print axioms collision_with_tails
#print axioms official_even_collision
end EvenChord
