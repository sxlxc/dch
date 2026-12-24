module
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeTree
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

open SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)

variable {s t : ArchivePath.State} {z : SiteData} {h f a : Heap}

theorem Released.single (out : Released z s t a f false) :
    ∃ n m, Rep (t.reg 0) (t.reg 24) (t.reg 25) z.entries n a ∧
      m ≤ 4*z.entries.length+4 ∧
      fastSplitter.openPhi z.entries n = z.splitterPhi + K_step*m := by
  obtain ⟨c,v,rest,rep⟩ := out.bodyRep
  obtain ⟨xs,n,m,eq,ready,⟨l,r,active⟩,phi⟩ :=
    Single.ready (show Single v z.entries c z.splitterPhi a from rep) rest
      out.split.eq out.split.sep
  have len := size_eq eq
  have bound := active.bound.1
  have enough := funded bound
  refine ⟨n,m,?_,len ▸ bound,?_⟩
  · have tree := ready.rep
    rw [eq] at tree
    exact tree
  change openPhi _ _ = _
  rw [openPhi,phi,closedSinglePhi,len]
  rw [len] at enough
  omega

def resumeBlocks : Routine 124 10 := .seq 27 resumeTree ((resetCursors.toRoutine 27).bank 92)

theorem resumeBlocks_runs (wrap : Suspended z true)
    (sp : Split s.heap z.storage f) (cur : s.reg 0 = z.handle) :
    ∃ t xs ys zs p q a g b, resumeBlocks.Runs s t 31 s.size ∧
      Blocks (base32 t) xs ys zs p q a g b f ∧
      values (xs ++ ys ++ zs) = z.entries ∧
      z.splitterPhi = joinedPhi p q xs.length ys.length zs.length ∧
      (∃ i, z.handle = .ptr i ∧ i ∉ t.heap ∧ s.heap.erase i = t.heap) ∧
      t.size + 1 = s.size ∧ ∀ i : Fin 124, 32 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨u,d,go,rel⟩ := resumeTree_runs wrap sp cur
  obtain ⟨c,v,rest,rep⟩ := rel.bodyRep
  obtain ⟨xs,ys,zs,p,q,a,b,l,eq,_,_,val⟩ :=
    (show JoinedRep v z.entries c z.splitterPhi d from rep)
  let k := base32 u
  let y := (k.put 31 (k.reg 11)).put 30 (k.reg 8)
  have ev : resetCursors.exec k = some y := by simp +decide [resetCursors,Step.exec,y,Store.put]
  have run : (resetCursors.toRoutine 27).Runs k y 3 k.size := (Step.sound _ _ ev).1
  have dh := rel.split.sep
  have df : (a ∪ b).Disjoint f := fun i m => dh i (Splitter.Full.below l.pkt m)
  obtain ⟨af,bf⟩ := (Finmap.disjoint_union_left ..).mp df
  have pkt := framePacket l.pkt (Finmap.Disjoint.symm _ _ dh)
  rw [Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ dh),
    Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ df),Finmap.union_assoc] at pkt
  obtain ⟨g,pk,ad,e⟩ := Splitter.Full.peel pkt ((Finmap.disjoint_union_right ..).mpr ⟨l.dis,af⟩)
  let ext := u.extra (R:=32) (K:=92)
  have call := (resetCursors.toRoutine 27).bank_runs ext run
  rw [show k.extend ext = u from Store.extend_base _] at call
  refine ⟨_,xs,ys,zs,p,q,a,g,b,(Routine.seq_runs 27 go call).mono le_rfl
    (max_le le_rfl go.output_size),?_,eq,val,rel.freed,rel.size,?_⟩
  · rw [base32,Store.base_extend]
    refine ⟨⟨?_,rel.split.eq.trans e,ad,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,bf,pk,?_,?_⟩
    all_goals simp +decide [y,Store.put,k,rest.nil,rest.unit,rest.same 0 (by decide),
      rest.same 24 (by decide),rest.same 25 (by decide),rest.same 7 (by decide),
      rest.same 8 (by decide),rest.same 9 (by decide),rest.same 11 (by decide),
      l.root,l.left,l.right,l.side.shape,l.side.left,l.side.right,l.cur]
  intro i m
  rw [← rel.keep i m]
  let j : Fin 92 := ⟨i.val-32,by omega⟩
  have e' : i = Fin.natAdd 32 j := by ext; simp [j]; omega
  rw [e'];simp [Store.extend,ext,Store.extra]

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
