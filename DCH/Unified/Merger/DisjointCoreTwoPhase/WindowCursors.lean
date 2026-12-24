module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Intervals
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReopenGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp
namespace Direct

/-- Stops are exclusive. Each child starts at one end of the parent
interval and stops before testing the other end. -/
structure Cursors (h : Heap) (l r : Word) (xs ys : List TaggedPoint) : Prop where
  left : Path h true l r xs.reverse
  right : Path h false r l ys

variable {s : State} {f g h : Heap} {pre mid post lane : List Loc} {z : SiteData} {l r : Word}

theorem cursors {x : Data} {b : Bool} {a c : Loc} (live : Live x h b)
    (eq : x.lane b = pre ++ a :: (mid ++ c :: post)) :
    Cursors h (.ptr a.addr) (.ptr c.addr)
      (points x b true (mid ++ [c])) (points x b false (a::mid)) := by
  have left := (live.backward (xs:=pre ++ [a]) (vs:=mid ++ [c]) (ys:=post)
    (by simpa using eq)).1
  have right := live.forward (xs:=pre) (vs:=a::mid) (ys:=c::post) (by simpa using eq)
  rw [← List.append_assoc] at left
  simp only [last,List.map_append,List.map_singleton,List.getLast?_append,
    List.getLast?_singleton,Option.some_or] at left
  exact ⟨left,right⟩

theorem singleton (h : Heap) (w : Word) : Cursors h w w [] [] := ⟨.done,.done⟩

theorem Cursors.mono {xs ys} (cur : Cursors f l r xs ys) (inc : Seed.Contains f g) :
    Cursors g l r xs ys := ⟨Scan.path_mono cur.left inc,Scan.path_mono cur.right inc⟩

theorem Cursors.divide {xs ys : List TaggedPoint} {c : ProtectedColoring z.entries.length}
    (cur : Cursors (f.erase z.addr) l r xs ys)
    (plain : z.owner = none) (flag : saved s (arg 4) = {z with closed := false}.flags)
    (reads : Reads (f.erase z.addr) lane z)
    (pivots : ∀ i x, c.Uncolored i → (z.entries.drop (i-1)).head? = some x →
      ∃ v a b, x.2 = .ptr v.cache ∧ ShadowNeighbors lane v (some b) (some a)) :
    CanDivide s z c f l r (xs.length + ys.length) := by
  intro i x hit key
  obtain ⟨v,a,b,eq,at_⟩ := pivots i x hit key
  obtain ⟨right,left⟩ := reads.faces at_
  exact ⟨_,_,⟨plain,flag,cur.left,cur.right,v,a,b,eq,left,right⟩,by simp⟩

end Direct

end DCH.Unified.Merger.DisjointCoreTwoPhase
