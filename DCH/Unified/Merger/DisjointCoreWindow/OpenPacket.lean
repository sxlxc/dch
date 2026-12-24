module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step Item)
open InitLane (Wide)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)

namespace PacketSite

def opened (z : SiteData) (side : Bool) (vs : List Loc) (ks : List ℝ)
    (root : Word) (n : ℕ) (a : Heap) : SiteData :=
  { z with
    handle := root, inner := vs, keys := ks, closed := false, polarity := side,
    leftUsed := false, rightUsed := false, storage := a,
    splitterPhi := fastSplitter.openPhi (ks.zip (vs.map fun v => Word.ptr v.cache)) n }

def flag (side : Bool) : ℝ := if side then 1 else 0

/-- The new open root and both fingers replace the detached archive links.
Load the start locator from the chosen boundary, leaving 33 and 34 intact. -/
def install (side high : Bool) : Step 35 10 := .seqList [
  .const (flag side) 2, .write 32 0 24, .write 32 1 25, .write 32 4 0, .write 32 6 2,
  .read 32 (if high then 3 else 2) 0, .read 0 4 0, .copy 34 1]

variable {z : SiteData} {side high : Bool} {vs : List Loc} {ks : List ℝ} {n : ℕ}
  {p q : Word} {s : Wide} {h f a : Heap}

theorem change (z : SiteData) (p q l r root : Word) (side : Bool) (vs : List Loc)
    (ks : List ℝ) (n : ℕ) (a : Heap) :
    Function.update (Function.update (Function.update (Function.update (siteRow z p q)
      0 l) 1 r) 4 root) 6 (.scalar (flag side)) =
    siteRow (opened z side vs ks root n a) l r := by
  funext i
  fin_cases i <;> try rfl
  cases side <;> norm_num [siteRow,opened,SiteData.flags,flag]

theorem install_runs (ready : SiteReady h z high p q) (sp : Split s.heap h f)
    (cur : s.reg 32 = .ptr z.addr) (side : Bool) (vs : List Loc) (ks : List ℝ) (n : ℕ) (a : Heap) :
    let y := opened z side vs ks (s.reg 0) n a
    let g := h.insert z.addr (siteRow y (s.reg 24) (s.reg 25))
    ∃ t, ((install side high).toRoutine 8).Runs s t 15 s.size ∧ Split t.heap g f ∧
      SiteReady g y high (s.reg 24) (s.reg 25) ∧ t.reg 32 = .ptr y.addr ∧
      t.reg 0 = .ptr (boundary y high).vertex.addr ∧ t.reg 1 = s.reg 34 ∧
      t.reg 33 = s.reg 33 ∧ t.reg 34 = s.reg 34 ∧ t.size = s.size := by
  intro y g
  let e := boundary z high
  let t : Wide := ⟨(((s.put 2 (.scalar (flag side))).put 0 (.ptr e.vertex.addr)).put 1
    (s.reg 34)).reg,s.heap.insert z.addr (siteRow y (s.reg 24) (s.reg 25))⟩
  have same : boundary y high = e := by cases high <;> rfl
  have tag : (siteRow y (s.reg 24) (s.reg 25)) (if high then 3 else 2) = .ptr e.addr := by
    cases high <;> rfl
  have ne : e.addr ≠ z.addr := ready.diff.symm
  have lk : s.heap.lookup e.addr = some (boundRow e) := sp.read ready.bound
  have update := change z p q (s.reg 24) (s.reg 25) (s.reg 0) side vs ks n a
  have ev : (install side high).exec s = some t := by
    simp +decide [install,Step.seqList,Step.exec,Store.put,cur,sp.read ready.site,
      update,show opened z side vs ks (s.reg 0) n a = y from rfl,tag,Finmap.lookup_insert_of_ne _ ne,lk,t]
    all_goals rfl
  have m := Finmap.mem_of_lookup_eq_some ready.site
  refine ⟨t,(Step.sound _ _ ev).1,sp.insert (sp.sep _ m) _,⟨Finmap.lookup_insert _,?_,?_⟩,
    cur,?_,rfl,rfl,rfl,?_⟩
  · rw [same];exact (Finmap.lookup_insert_of_ne _ ne).trans ready.bound
  · rw [same];exact ready.diff
  · rw [same];rfl
  simp only [Store.size,t,keys_insert_eq,Finset.insert_eq_of_mem
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sp.read ready.site)))]

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
