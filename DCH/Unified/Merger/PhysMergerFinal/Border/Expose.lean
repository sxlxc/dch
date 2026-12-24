module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Ordinary
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeBody
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}

def Edge {n : ℕ} (c : ProtectedColoring n) :=
  c.beforeBlue.val = 0 ∨ c.redEnd.val = n

theorem constant {xs : List Item} {a : Heap} {v : Regs} {l r m : ℕ}
    {color : ProtectedColoring xs.length} (active : SplitterFast.Active xs a v color m l r)
    (end_ : Edge color) : m ≤ 8 := by
  rcases end_ with h | h
  · have near := active.bound.2.1
    have := active.guard.red
    simpa [Near,show l = 0 by omega] using near
  have near := active.bound.2.2
  have := active.guard.blue
  have := active.guard.bound
  simpa [Near,show r = xs.length+1 by omega] using near

def Exposed (x : SiteData) :=
  ∃ c, Wrapped false Single x.handle x.entries c x.splitterPhi x.storage ∧ Edge c

theorem exposed_runs (edge : Exposed x)
    (sp : Split u.heap x.storage f) (cur : u.reg 0 = x.handle) :
    ∃ y a n m, resumeTree.Runs u y 27 u.size ∧ Released x u y a f false ∧
      Rep (y.reg 0) (y.reg 24) (y.reg 25) x.entries n a ∧
      m ≤ 8 ∧ fastSplitter.openPhi x.entries n = x.splitterPhi + K_step*m := by
  obtain ⟨c,⟨v,a,header,rep⟩,edge⟩ := edge
  have hd : Header false ((base32 u).reg 0) v a x.storage := cur.symm ▸ header
  obtain ⟨t,run,hp,dis,rest⟩ := unpack_runs hd sp.eq sp.sep
  obtain ⟨xs,n,m,eq,ready,⟨l,r,active⟩,phi⟩ := Single.ready rep rest hp dis
  have len := size_eq eq
  have enough := funded active.bound.1
  have small := constant active (by simpa only [Edge,reindex,len] using edge)
  let ext := u.extra (R:=32) (K:=92)
  have call := unpack.bank_runs ext run
  rw [show (base32 u).extend ext = u from Store.extend_base _] at call
  refine ⟨_,a,n,m,call,⟨⟨hp,dis⟩,?_,?_,?_,c,v,?_,rep⟩,?_,small,?_⟩
  · obtain ⟨i,eq,off,store⟩ := header
    have df : i ∉ f := sp.sep _ (by rw [store];simp)
    have absent : i ∉ a ∪ f := fun m => (Finmap.mem_union.mp m).elim off df
    refine ⟨i,eq,show i ∉ t.heap by rw [hp];exact absent,?_⟩
    change _ = t.heap
    rw [sp.eq,store,← Finmap.insert_union,hp]
    apply Finmap.ext_lookup
    intro k
    by_cases e : k = i
    · subst k;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr absent]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  · change t.heap.keys.card + 1 = u.heap.keys.card
    rw [hp,sp.eq,FingerTree24Mut.rows_union_card dis,FingerTree24Mut.rows_union_card sp.sep,
      header.card];omega
  · intro i h
    let k : Fin 92 := ⟨i.val-32,by omega⟩
    have eq : i = Fin.natAdd 32 k := by ext; simp [k]; omega
    rw [eq];simp [Store.extend,ext,Store.extra]
  · rw [base32,base32,Store.base_extend];exact rest
  · have tree := ready.rep
    rw [eq] at tree
    exact tree
  change openPhi _ _ = _
  rw [openPhi,phi,closedSinglePhi,len]
  rw [len] at enough
  omega

end DCH.Unified.Merger.PhysMergerFinal.Border
