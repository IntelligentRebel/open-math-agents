import OMAStatements.S_arxiv_2010_11023

namespace LadderWindow
open OMA.S_arxiv_2010_11023

abbrev V := Vertex 2 4
def leftEnd : V := (0, 0)
def rightEnd : V := (3, 0)
def D (u v : V) : ℕ := augmentedDistance leftEnd rightEnd u v

/-- Every ordered pair of landmarks misses a pair of distinct vertices. -/
theorem no_pair : ∀ s t : V, ∃ u v : V,
    u ≠ v ∧ D u s = D v s ∧ D u t = D v t := by
  decide +kernel

/-- The two upper corners and the next upper vertex resolve the core. -/
theorem three_landmarks : ∀ u v : V,
    D u leftEnd = D v leftEnd → D u rightEnd = D v rightEnd →
    D u (1, 0) = D v (1, 0) → u = v := by
  decide +kernel

#print axioms no_pair
#print axioms three_landmarks
end LadderWindow
