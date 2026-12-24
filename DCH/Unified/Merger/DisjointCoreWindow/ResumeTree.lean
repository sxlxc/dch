module
public import DCH.Unified.Merger.DisjointCoreWindow.EditSides
public import DCH.Unified.Merger.DisjointCoreWindow.DirectTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

open SplitterFast Splitter
open FingerTree24Mut (Item)

variable {s t : ArchivePath.State} {z : SiteData} {h f a : Heap} {x : Data}

abbrev base32 (s : ArchivePath.State) := s.base (R:=32) (K:=92)

def Suspended (z : SiteData) (j : Bool) :=
  ∃ c, Wrapped j (body j) z.handle z.entries c z.splitterPhi z.storage

theorem suspended_of_closed (cl : CutList.ClosedSite x h z) (ne : z.inner ≠ []) :
    ∃ j, Suspended z j := by
  obtain ⟨c,tree⟩ := cl.tree
  have len : z.entries.length = z.inner.length := by simp [SiteData.entries,cl.length]
  rcases (show closed _ _ _ _ _ from tree) with ⟨_,eq,_⟩|⟨_,j,b⟩
  · rw [eq] at len
    exact (ne (List.length_eq_zero_iff.mp len.symm)).elim
  exact ⟨j,c,b⟩

structure Released (z : SiteData) (s t : ArchivePath.State) (a f : Heap) (j : Bool) : Prop where
  split : Split t.heap a f
  freed : ∃ i, z.handle = .ptr i ∧ i ∉ t.heap ∧ s.heap.erase i = t.heap
  size : t.size + 1 = s.size
  keep : ∀ i : Fin 124, 32 ≤ i.val → t.reg i = s.reg i
  bodyRep : ∃ c v, Restored (base32 s) (base32 t) v j ∧ body j v z.entries c z.splitterPhi a

def resumeTree : Routine 124 10 := unpack.bank 92

theorem resumeTree_runs {j : Bool} (wrap : Suspended z j)
    (sp : Split s.heap z.storage f) (cur : s.reg 0 = z.handle) :
    ∃ t a, resumeTree.Runs s t 27 s.size ∧ Released z s t a f j := by
  obtain ⟨c,v,a,header,rep⟩ := wrap
  have hd : Header j ((base32 s).reg 0) v a z.storage := cur.symm ▸ header
  obtain ⟨u,run,hp,dis,rest⟩ := unpack_runs hd sp.eq sp.sep
  let ext := s.extra (R:=32) (K:=92)
  have call := unpack.bank_runs ext run
  rw [show (base32 s).extend ext = s from Store.extend_base _] at call
  refine ⟨_,a,call,⟨⟨hp,dis⟩,?_,?_,?_,c,v,?_,rep⟩⟩
  · obtain ⟨i,eq,off,store⟩ := header
    have df : i ∉ f := sp.sep _ (by rw [store];simp)
    have absent : i ∉ a ∪ f := fun m => (Finmap.mem_union.mp m).elim off df
    refine ⟨i,eq,show i ∉ u.heap by rw [hp];exact absent,?_⟩
    change _ = u.heap
    rw [sp.eq,store,← Finmap.insert_union,hp]
    apply Finmap.ext_lookup
    intro k
    by_cases e : k = i
    · subst k;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr absent]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  · change u.heap.keys.card + 1 = s.heap.keys.card
    rw [hp,sp.eq,FingerTree24Mut.rows_union_card dis,FingerTree24Mut.rows_union_card sp.sep,
      header.card];omega
  · intro i m
    let k : Fin 92 := ⟨i.val-32,by omega⟩
    have eq : i = Fin.natAdd 32 k := by ext; simp [k]; omega
    rw [eq];simp [Store.extend,ext,Store.extra]
  · rw [base32,base32,Store.base_extend];exact rest

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
