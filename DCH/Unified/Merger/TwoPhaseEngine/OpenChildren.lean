module
public import DCH.Unified.Merger.TwoPhaseEngine.ChildShots
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open FingerTree24SplitJoin

def OpenHandle (h : Heap) (j : ColumnRay.Shot) :=
  j.site.closed = false ∧ Seed.Contains j.site.storage h ∧
    ∃ n, Rep j.site.handle j.p j.q j.site.entries n j.site.storage ∧
      j.site.splitterPhi = fastSplitter.openPhi j.site.entries n

theorem Fingers.handle {j : ColumnRay.Shot}
    (fingers : Fingers j z prev next) (sub : Seed.Contains z.storage h)
    (tree : Rep z.handle prev next z.entries n z.storage)
    (phi : z.splitterPhi = fastSplitter.openPhi z.entries n) : OpenHandle h j := by
  unfold OpenHandle
  rw [fingers.heap,fingers.data,fingers.phi,fingers.root,fingers.first,fingers.last]
  exact ⟨fingers.open_,sub,n,tree,phi⟩

theorem take_entries (z : SiteData) (i : ℕ) (h : Heap) (q : ℕ) (root : Word) :
    (takeSite z i h q root).entries = z.entries.take i := by
  simp only [SiteData.entries,takeSite,List.map_take]
  generalize z.keys = ks
  generalize z.inner.map _ = vs
  induction i generalizing ks vs with
  | zero => simp
  | succ i ih => cases ks <;> cases vs <;> simp [ih]

theorem drop_entries (z : SiteData) (i : ℕ) (h : Heap) (q : ℕ) (root : Word) :
    (dropSite z i h q root).entries = z.entries.drop (i-1) := by
  simp only [SiteData.entries,dropSite,List.map_drop]
  generalize z.keys = ks
  generalize z.inner.map _ = vs
  generalize i - 1 = j
  induction j generalizing ks vs with
  | zero => simp
  | succ i ih => cases ks <;> cases vs <;> simp [ih]

theorem child_sub {a b : Heap} (part : Split s'.heap (a ∪ b) g)
    (hd : z.addr ∈ g) (sep : a.Disjoint b) (inc : Seed.Contains (s'.heap.erase z.addr) h) :
    Seed.Contains a h ∧ Seed.Contains b h := by
  have sub := swapSplit ((swapSplit part).erase hd)
  exact ⟨fun _ _ rd => inc _ _ (sub.read ((show Split (a ∪ b) a b from ⟨rfl,sep⟩).read rd)),
    fun _ _ rd => inc _ _ (sub.read (ColumnRay.included rfl sep _ _ rd))⟩


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
