module
public import DCH.Unified.Merger.DisjointCore.IncidentWrites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open scoped Classical

def addIndexedOwner : Micro := .seq addOwner writeOwnerSlots

def Away (z : SiteData) (v : Loc) (i : IncidentRec) :=
  v.node ≠ z.addr ∧ v.addr ≠ z.addr ∧ i.addr ≠ z.addr

theorem OwnerPath.keep {h g : Heap} {v : Loc} {i : IncidentRec} {z : SiteData}
    (path : OwnerPath h v i) (apart : Away z v i)
    (rd : ∀ j, j ≠ z.addr → ∀ r, h.lookup j = some r → g.lookup j = some r) :
    OwnerPath g v i := by
  obtain ⟨a,lk,u,w⟩ := path.loc
  obtain ⟨b,p,q⟩ := path.node
  exact ⟨⟨⟨a,rd _ apart.2.1 _ lk,u,w⟩,rd _ apart.2.2 _ path.record⟩,b,rd _ apart.1 _ p,q⟩

theorem addIndexedOwner_runs {s : Mem} {z : SiteData} {p q : Word} {i j k m : IncidentRec}
    (site : s.reg 0 = .ptr z.addr) (read : s.heap.lookup z.addr = some (siteRow z p q))
    (vacant : z.owner = none) (a b c d : Loc)
    (l : s.reg 1 = .ptr a.node) (r : s.reg 2 = .ptr b.node)
    (ls : s.reg 3 = .ptr c.node) (rs : s.reg 4 = .ptr d.node)
    (pa : OwnerPath s.heap a i) (pb : OwnerPath s.heap b j)
    (pc : OwnerPath s.heap c k) (pd : OwnerPath s.heap d m)
    (ai : Away z a i) (bj : Away z b j) (ck : Away z c k) (dm : Away z d m) :
    ∃ (t : Mem) (n : ℕ), let o : OwnerRec := ⟨n,a,b,c,d⟩
      (addIndexedOwner.toRoutine 9).Runs s t 49 (s.size+1) ∧ n ∉ s.heap ∧
      t.heap = setOwners (single n (ownerRow o z.addr) ∪
        s.heap.insert z.addr (siteRow (z.assign o) p q)) i j k m o ∧
      t.heap.keys = insert n s.heap.keys := by
  obtain ⟨u,n,go,fr,_,ptr,sp,_⟩ := addOwner_runs site read vacant a b c d l r ls rs
  let o : OwnerRec := ⟨n,a,b,c,d⟩
  have keep (a) (ne : a ≠ z.addr) (row) (lk : s.heap.lookup a = some row) :
      u.heap.lookup a = some row := by
    rw [sp.eq]
    exact TieBookWrapper.rightRead sp.sep ((Finmap.lookup_insert_of_ne _ ne).trans lk)
  have own : u.heap.lookup o.addr = some (ownerRow o z.addr) := by
    rw [sp.eq]
    exact TieBookWrapper.leftRead (Finmap.lookup_insert _)
  obtain ⟨t,run,h,keys,_⟩ := writeOwnerSlots_runs ptr own (pa.keep ai keep) (pb.keep bj keep)
    (pc.keep ck keep) (pd.keep dm keep)
  refine ⟨t,n,(Routine.seq_runs 9 go run).mono le_rfl (max_le le_rfl go.output_size),
    fr,h.trans (congrArg (fun f => setOwners f i j k m o) sp.eq),?_⟩
  rw [keys,sp.eq,single,← Finmap.insert_union,Finmap.empty_union]
  ext v
  have live := Finmap.mem_of_lookup_eq_some read
  simp only [Finmap.mem_keys,Finmap.mem_insert,Finset.mem_insert]
  grind

end DCH.Unified.Merger.DisjointCore
