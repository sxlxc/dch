module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem Micro)

def releasePair : Micro := .seq clearSlots (.seq (.write 0 5 8) (.free 5))
def releaseCurrent : Micro := .ifEq 0 8 .skip
  (.seq (.read 0 5 5) (.ifEq 5 8 .skip releasePair))

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {z : SiteData} {o : OwnerRec} {dead : Finset ℕ} {s : Mem}

theorem releasePair_exec (graph : Graph x r h) (fresh : ∀ v ∈ x.all, (tab v).addr ∉ h)
    (st : Retiring x g tab dead) (sp : Split s.heap g f) (m : z ∈ x.both)
    (n : z.owner = some o) (alive : o.addr ∉ dead) (cur : s.reg 0 = .ptr z.addr)
    (ptr : s.reg 5 = .ptr o.addr) (nil : s.reg 8 = .nil) :
    ∃ t, releasePair.exec s = some t ∧ Split t.heap (retire g tab z o) f := by
  obtain ⟨⟨p,q,site⟩,row⟩ := st.sites z m o n
  obtain ⟨l,r,a,b⟩ := Placement.ownerEnds graph o (List.mem_filterMap.mpr ⟨z,m,n⟩)
  have path (v) (mv : v ∈ x.all) := path_frame sp (st.paths v mv)
  obtain ⟨t,go,hp,pos,addr,zero,_⟩ := clearSlots_exec ptr nil (sp.read (row alive))
    (path _ l) (path _ r) (path _ a) (path _ b)
  have he : t.heap = eraseIndex s.heap tab o := hp
  obtain ⟨⟨_,_,rd⟩,_,_⟩ := owner_access graph m n
  have old : t.heap.lookup z.addr = some (siteRow (Pruned dead z o) p q) := by
    rw [he,eraseIndex_keep graph fresh (List.mem_filterMap.mpr ⟨z,m,n⟩ : o ∈ owners x)
      _ _ (Finmap.mem_of_lookup_eq_some rd)]
    exact sp.read site
  let w := {t with heap := updField t.heap (some z.addr) 5 .nil}
  have write : (Step.write 0 5 8).exec t = some w := by
    simp [Step.exec,pos,cur,old,zero,w,updField]
  have valid : o.addr ∈ w.heap := by
    simpa [w,← Finmap.mem_keys,he,eraseIndex,eraseSlots] using
      Finmap.mem_of_lookup_eq_some (sp.read (row alive))
  refine ⟨{w with heap := w.heap.erase o.addr},?_,?_⟩
  · rw [releasePair,Step.exec,go,Option.bind_some,Step.exec,write,Option.bind_some]
    simp [Step.exec,show w.reg 5 = _ from addr,valid]
  change Split (updField t.heap (some z.addr) 5 .nil |>.erase o.addr) _ _
  rw [he];exact retire_frame graph st m n alive sp

/-- Repeated header pointers are safe. The first visit clears the owner field
before releasing the row. Later visits observe nil and skip the release. -/
theorem releaseCurrent_exec (graph : Graph x r h) (fresh : ∀ v ∈ x.all, (tab v).addr ∉ h)
    (st : Retiring x g tab dead) (sp : Split s.heap g f)
    (m : z ∈ x.both) (n : z.owner = some o) (cur : s.reg 0 = .ptr z.addr)
    (nil : s.reg 8 = .nil) :
    ∃ t, releaseCurrent.exec s = some t ∧
      if o.addr ∈ dead then Split t.heap g f else Split t.heap (retire g tab z o) f := by
  obtain ⟨⟨p,q,site⟩,_⟩ := st.sites z m o n
  have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
  rw [releaseCurrent]
  by_cases e : o.addr ∈ dead
  · have rd := sp.read site
    rw [Pruned,ite_eq_left e] at rd
    refine ⟨s.put 5 .nil,?_,by rw [ite_eq_left e];exact sp⟩
    simp +decide [Step.exec,cur,rd,siteRow,unowned,optPtr,Store.put,nil]
  have rd := sp.read site
  rw [Pruned,ite_eq_right e] at rd
  let v := s.put 5 (.ptr o.addr)
  obtain ⟨t,go,out⟩ := releasePair_exec (s:=v) graph fresh st sp m n e cur rfl nil
  refine ⟨t,?_,by rw [ite_eq_right e];exact out⟩
  rw [Step.exec,ite_eq_right ne,Step.exec,Step.exec_read _ _ _ cur rd,Option.bind_some]
  have field : (siteRow z p q) 5 = .ptr o.addr := by
    change optPtr (z.owner.map OwnerRec.addr) = _
    rw [n];rfl
  rw [field,Step.exec,ite_eq_right (show v.reg 5 ≠ v.reg 8 by
    change Word.ptr _ ≠ s.reg 8;simp [nil])]
  exact go

end DCH.Unified.Merger.DisjointCoreWindow
