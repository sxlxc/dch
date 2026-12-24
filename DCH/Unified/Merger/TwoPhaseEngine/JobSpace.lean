module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open SplitterFast (fastSplitter)

/-- A split spends a probe, allocates one header and duplicates the pivot. -/
def occupancy (js : List (Job S T H)) (done : List SiteData) :=
  DisjointCore.slots (js.map Job.z ++ done) + 2 * probes js

def fitsStorage (z : SiteData) := z.storage.keys.card ≤ fastSplitter.C * (1 + z.inner.length)

def Space (m : ℕ) (js : List (Job S T H)) (done : List SiteData) :=
  occupancy js done ≤ m ∧ ∀ j ∈ js, fitsStorage j.z

def peak (base : Heap) (m : ℕ) :=
  base.keys.card + (6 + fastSplitter.C) * m + 6 + fastSplitter.C * m

theorem storage_closed {z : SiteData}
    (tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) :
    fitsStorage z := by
  obtain ⟨_,rep⟩ := tree
  apply (fastSplitter.space rep).trans
  rw [SiteData.entries,List.length_zip,List.length_map]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (min_le_right ..) _)

theorem OpenHandle.storage (rep : OpenHandle h l) : fitsStorage l.site := by
  obtain ⟨_,_,_,tree,_⟩ := rep
  obtain ⟨xs,shape,eq,_⟩ := tree.unpack
  have len := congrArg List.length eq
  simp only [FingerTree24SplitJoin.entries,List.length_map,SiteData.entries,List.length_zip] at len
  exact shape.card_le.trans (Nat.mul_le_mul (show 2 ≤ fastSplitter.C from
    le_trans (by decide : 2 ≤ 1000) SplitterFast.cap_min) (by omega))

theorem fitsStorage.ids {z : SiteData} (small : fitsStorage z) :
    z.ids.length ≤ (6 + fastSplitter.C) * (1 + z.inner.length) := by
  have opt (o : Option ℕ) : o.toList.length ≤ 1 := by cases o <;> simp
  have := opt (z.lo.line.map Line.addr)
  have := opt (z.hi.line.map Line.addr)
  have := opt (z.owner.map OwnerRec.addr)
  simp only [SiteData.ids,List.length_append,List.length_cons,List.length_nil,
    Finset.length_toList,Nat.add_mul]
  unfold fitsStorage at small
  omega

variable {m : ℕ}

theorem Space.size {bottom : Word} (room : Space m js done) (pre : Layout base s js done bottom) :
    s.size ≤ base.keys.card + (6 + fastSplitter.C) * m := by
  obtain ⟨⟨o,part,keys⟩,_,clean,_⟩ := pre
  rw [Store.size,part.eq,rows_union_card part.sep,keys,add_comm]
  apply Nat.add_le_add_left
  apply le_trans (List.toFinset_card_le _)
  have bound : DisjointCore.slots (js.map Job.z ++ done) ≤ m :=
    (Nat.le_add_right ..).trans room.1
  apply le_trans _ (Nat.mul_le_mul_left _ bound)
  apply archiveSize
  intro z mz
  rcases List.mem_append.mp mz with mem|mem
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    exact (room.2 _ ma).ids
  exact (storage_closed (clean z mem).suspended.2).ids

theorem Space.cap {bottom : Word} (room : Space m (j::js) done) (pre : Layout base s (j::js) done bottom) :
    j.cap s ≤ peak base m := by
  have bound := room.size pre
  have live := room.1
  simp only [occupancy,DisjointCore.slots,List.map_cons,List.cons_append,List.sum_cons,
    List.length_cons] at live
  have len : 1 + j.z.entries.length ≤ m := by
    rw [SiteData.entries,List.length_zip,List.length_map];omega
  unfold Job.cap peak
  have := Nat.mul_le_mul_left fastSplitter.C len
  split <;> omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
