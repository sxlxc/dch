module
public import DCH.Unified.Merger.DisjointCoreBack.Owner
public import DCH.Unified.Merger.DisjointCore.BookedRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row)
open FingerTree24Mut (Step)
open scoped Classical

structure Destination (x : Data) (h : Heap) (z : Job) (v : Loc) (u : IncidentRec) : Prop where
  path : RoutedLoc h v u
  lane : ∃ b, v ∈ x.lane b
  locator : Away x v.addr
  index : Away x u.addr
  sep : DisjointCore.Away z.site v u

variable {s : OwnerStore} {x : Data} {h g : Heap} {j : DCH.Merger.Bypasses} {z : Job} {w : Word}
    {v : Loc} {a b c d : IncidentRec}

theorem Destination.follow (dest : Destination x h z v a) (t : Tracks x j g)
    (same : ∀ i, Away x i → g.lookup i = h.lookup i) : OwnerPath g v a := by
  obtain ⟨r,lk,p,q⟩ := dest.path.loc
  refine ⟨⟨⟨_,(same _ dest.locator).trans lk,p,q⟩,(same _ dest.index).trans dest.path.record⟩,?_⟩
  obtain ⟨side,m⟩ := dest.lane
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have len : i < (DisjointCoreFront.path x side).length := by simp [DisjointCoreFront.path,MergerReplace.Search.model,hi]
  have eq : addr x side i = (x.lane side)[i].node := by
    simp [addr,nodes,MergerReplace.Search.atAddr,hi]
  rw [← eq]
  refine ⟨_,(t.lane side).nodeRow i len,?_⟩
  simp [TaggedBridgeSearch.taggedRow,tags,MergerReplace.Search.atAddr,hi]

def attachIndexed := (addIndexedOwner.toRoutine 9).bank 2
def installOneIndexed : Routine 18 10 := .seq 8 (unpackBox.toRoutine 8)
  attachIndexed

theorem installOneIndexed_runs (ready : z.Ready x s.heap w) (t : Tracks x j s.heap)
    (cur : s.reg 16 = .ptr z.box)
    (da : Destination x s.heap z z.l a) (db : Destination x s.heap z z.r b)
    (dc : Destination x s.heap z z.a c) (dd : Destination x s.heap z z.b d) :
    ∃ u i g, installOneIndexed.Runs s u 67 (s.size+1) ∧ u.reg 16 = w ∧ u.reg 17 = s.reg 17 ∧
      i ∉ s.heap ∧ u.heap.keys = insert i s.heap.keys ∧ z.Written u.heap i ∧
      Tracks x j u.heap ∧ u.heap = setOwners g a b c d (z.owner i) ∧
      ∀ k, Away x k → k ∈ s.heap → k ≠ z.site.addr → g.lookup k = s.heap.lookup k := by
  obtain ⟨r,rd,l,q,lo,hi,h,n⟩ := ready.inbox
  let v := ((s.put 1 (.ptr z.l.node)).put 2 (.ptr z.r.node)).put 3 (.ptr z.a.node)
  let y := ((v.put 4 (.ptr z.b.node)).put 0 (.ptr z.site.addr)).put 16 w
  have ev : unpackBox.exec s = some y := by
    simp +decide [unpackBox,Step.seqList,Step.exec,Store.put,cur,rd,l,q,lo,hi,h,n,y,v]
  have go : (unpackBox.toRoutine 8).Runs s y 11 s.size := (Step.sound _ _ ev).1
  let g := y
  have tg : Tracks x j g.heap := t
  have keys : g.heap.keys = s.heap.keys := rfl
  have same (i) (_ : Away x i) : g.heap.lookup i = s.heap.lookup i := rfl
  have get (i : Fin 16) : (g.base (K:=2)).reg i = y.reg (Fin.castAdd 2 i) := rfl
  obtain ⟨u,i,run,fr,out,dom⟩ := addIndexedOwner_runs (s:=g.base (K:=2))
    ((get 0).trans (show y.reg 0 = .ptr z.site.addr from rfl))
    ((same _ ready.apart).trans ready.header) ready.vacant z.l z.r z.a z.b
    (get 1) (get 2) (get 3) (get 4) (da.follow tg same) (db.follow tg same)
    (dc.follow tg same) (dd.follow tg same) da.sep db.sep dc.sep dd.sep
  have call := (addIndexedOwner.toRoutine 9).bank_runs (g.extra (K:=2)) run
  rw [Store.extend_base] at call
  let base := (g.heap.insert z.site.addr (siteRow (z.site.assign (z.owner i)) z.before z.after_)).insert
    i (ownerRow (z.owner i) z.site.addr)
  have written : u.heap = setOwners base a b c d (z.owner i) := by
    rw [out,single,← Finmap.insert_union,Finmap.empty_union];rfl
  have fresh : i ∉ s.heap := by rw [← Finmap.mem_keys,← keys,Finmap.mem_keys];exact fr
  have before (k) (mem : k ∈ s.heap) (ne : k ≠ z.site.addr) : base.lookup k = g.heap.lookup k := by
    unfold base
    rw [Finmap.lookup_insert_of_ne _ (show k ≠ i from fun eq => fresh (eq ▸ mem)),
      Finmap.lookup_insert_of_ne _ ne]
  have after (k) (l : a.addr ≠ k) (r : b.addr ≠ k) (u₁ : c.addr ≠ k) (v₁ : d.addr ≠ k) :
      u.heap.lookup k = base.lookup k := by
    rw [written,setOwners]
    simp only [updField_lookup_ne _ _ (mt Option.some.inj l),updField_lookup_ne _ _ (mt Option.some.inj r),
      updField_lookup_ne _ _ (mt Option.some.inj u₁),updField_lookup_ne _ _ (mt Option.some.inj v₁)]
  have save (k : Fin 2) : (u.extend (g.extra (K:=2))).reg (Fin.natAdd 16 k) =
      y.reg (Fin.natAdd 16 k) := by simp [Store.extend,Store.extra,g]
  refine ⟨_,i,base,(Routine.seq_runs 8 go call).mono
    (by decide) ?_,save 0,save 1,fresh,dom.trans (congrArg (insert i) keys),⟨?_,?_⟩,tg.move ?_,written,
    fun k off mem ne => (before _ mem ne).trans (same _ off)⟩
  · change max s.size (s.size+1) ≤ _
    omega
  · have off {v u} (dest : Destination x s.heap z v u) : u.addr ≠ i :=
      fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some dest.path.record)
    exact (after i (off da) (off db) (off dc) (off dd)).trans (Finmap.lookup_insert _)
  · have ne : z.site.addr ≠ i := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some ready.header)
    exact (after _ da.sep.2.2 db.sep.2.2 dc.sep.2.2 dd.sep.2.2).trans
      ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _))
  intro side k mem
  have off {i} (a : Away x i) : i ≠ k := fun eq => a side (eq.symm ▸ mem)
  refine (after _ (off da.index) (off db.index) (off dc.index) (off dd.index)).trans
    (before _ ?_ (off ready.apart).symm)
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp mem
  have eq : addr x side l = (nodes x side)[l] := by simp [addr,MergerReplace.Search.atAddr,hl]
  rw [← eq]
  exact Finmap.mem_of_lookup_eq_some ((t.lane _).nodeRow _ (by change l < (path x side).length; rwa [path_length]))

end DCH.Unified.Merger.DisjointCoreBack
