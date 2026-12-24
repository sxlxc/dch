module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentCommit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CoalescingStack
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open DCH.Unified.JoinDelete Cleanup Fusion
open scoped Classical

variable {s t : State} {b : Bool} {c : Contact} {v : Loc} {i j k n : ℕ}
    {g h f : Heap} {w : Word} {d : BoundRec} {S T : Finset Point} {H : Finset Shortcut}

theorem appendRow (part : Split h g f) (off : i ∉ h) (r : TieBookWrapper.Row) :
    g.Disjoint (single i r) ∧ Split (h.insert i r) (g ∪ single i r) f := by
  obtain ⟨a,z⟩ := part.fresh off
  have dis : g.Disjoint (single i r) :=
    rows_disjoint_comm (rows_disjoint_insert_left (TieBookWrapper.emptySep _) a)
  refine ⟨dis,?_⟩
  rw [rows_union_comm dis,single,← Finmap.insert_union,Finmap.empty_union]
  exact part.insert z r

theorem cutSplit (d : BoundRec) (off : k ∉ h) :
    isolated (cutEnd d k) .nil ∧
    Split (h.insert k (boundRow (cutEnd d k))) (descriptor (cutEnd d k) .nil) h := by
  refine ⟨TieBookWrapper.emptySep _,?_⟩
  change Split _ ((∅ : Heap) ∪ single k _) _
  rw [Finmap.empty_union]
  exact (show Split h ∅ h from ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩).insert off _

def endRows (g : Heap) (c : Contact) (b : Bool) (v : Loc) (i j : ℕ) :=
  (g.insert i (lineRow (mirror c b v i))).insert j (boundRow (reverseEnd c b v i j))

theorem endSplit (line : i ∉ g) (bound : j ∉ g.insert i (lineRow (mirror c b v i))) :
    isolated (reverseEnd c b v i j) .nil ∧
    Split (endRows g c b v i j) (descriptor (reverseEnd c b v i j) .nil) g :=
  appendRow ((show Split g ∅ g from ⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩).insert
    line (lineRow (mirror c b v i))) bound (boundRow (reverseEnd c b v i j))

theorem Fragment.streak (a : Fragment s t false c v i j k n) {m : ℕ} {job : Option BandJob}
    (more : PendingRows (reverseEnd c false v i j) (endRows s.heap c false v i j)
      (saved s (arg 3)) m g w job) :
    Streak t.heap (saved t (arg 3)) m g w job := by
  have ptr : saved t (arg 3) = .ptr n := by rw [a.bank];exact Function.update_self ..
  obtain ⟨own,part⟩ := cutSplit (reverseEnd c false v i j) a.cut
  rw [ptr,a.heap]
  exact .mk a.header own part more

theorem Fragment.flush (a : Fragment s t false c v i j k n)
    (bar : Barrier s.heap (saved s (arg 3))) (x : ℝ) (e : EdgeEquality S T H) :
    ReverseBatch t.heap (saved t (arg 3)) [.reversed (.cut x) (.equality e)]
      s.heap (saved s (arg 3)) none := by
  obtain ⟨own,part⟩ := endSplit a.line a.bound
  exact .flush (xs:=[]) (a.streak (.stop bar own part))

theorem Fragment.join (a : Fragment s t false c v i j k n) {job : BandJob}
    (cuts : List (ℝ × ℝ)) (x y : ℝ) (e r : EdgeEquality S T H)
    (more : PendingRows (reverseEnd c false v i j) (endRows s.heap c false v i j)
      (saved s (arg 3)) cuts.length g w (some job)) :
    ReverseBatch t.heap (saved t (arg 3))
      (.reversed (.cut x) (.equality r) :: cutBands cuts ++ [.reversed (.equality e) (.cut y)])
      g w (some (e,r,job)) :=
  .join (a.streak more)

/-- The hardware scan at a barrier reclaims all four fresh rows. -/
theorem Fragment.release_prefix (a : Fragment s t false c v i j k n)
    (bar : Barrier s.heap (saved s (arg 3))) (zero : saved t (arg 9) = .nil)
    (x : ℝ) (e : EdgeEquality S T H) :
    ∃ u, packBody.Runs t u 384 t.size ∧ Hardware.Audited packBody t u 384 t.size ∧
      u.heap = s.heap ∧ saved u (arg 3) = saved s (arg 3) ∧
      saved u (cell 25) = saved t (cell 25) := by
  obtain ⟨_,u,go,hp,cur,top,_⟩ := (a.flush bar x e).run rfl rfl zero
  exact ⟨u,go,Hardware.audited go,hp,cur,top⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
