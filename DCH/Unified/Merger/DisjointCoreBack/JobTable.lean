module
public import DCH.Unified.Merger.DisjointCoreBack.IndexedJob
public import DCH.Unified.Merger.DisjointCore.OwnerUpdate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row)
open scoped Classical

def OutsideTable (x : Data) (a : IncidentTable) (i : ℕ) :=
  ∀ v ∈ x.all, (a v).addr ≠ i

def Job.ends (z : Job) := [z.l,z.r,z.a,z.b]

structure JobTable (x : Data) (h : Heap) (a : IncidentTable) (zs : List Job) : Prop where
  rows : ∀ v ∈ x.all, RoutedLoc h v (a v)
  loc : ∀ v ∈ x.all, Away x v.addr ∧ OutsideTable x a v.addr
  index : ∀ v ∈ x.all, Away x (a v).addr
  jobs : ∀ z ∈ zs, z.ends ⊆ x.all ∧ OutsideTable x a z.box ∧
    OutsideTable x a z.site.addr ∧ z.site.addr ∉ x.all.map Loc.addr

variable {x : Data} {h g : Heap} {a : IncidentTable} {zs : List Job} {z : Job} {i : ℕ}

theorem JobTable.move (t : JobTable x h a zs)
    (same : ∀ v ∈ x.all, g.lookup v.addr = h.lookup v.addr ∧
      g.lookup (a v).addr = h.lookup (a v).addr) : JobTable x g a zs := by
  refine ⟨?_,t.loc,t.index,t.jobs⟩
  intro v m
  obtain ⟨⟨r,lk,ptr,cut⟩,row⟩ := t.rows v m
  exact ⟨⟨_,(same _ m).1.trans lk,ptr,cut⟩,(same _ m).2.trans row⟩

theorem JobTable.dest (t : JobTable x h a (z::zs)) (off : Away x z.site.addr)
    {v : Loc} (n : v ∈ z.ends) : Destination x h z v (a v) := by
  obtain ⟨sub,_,idx,loc⟩ := t.jobs _ List.mem_cons_self
  have m := sub n
  have side : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨b,l⟩ := side
  exact ⟨t.rows _ m,⟨_,l⟩,(t.loc _ m).1,t.index _ m,
    fun e => off b (e ▸ List.mem_map_of_mem (f:=Loc.node) l),
    fun e => loc (e ▸ List.mem_map_of_mem (f:=Loc.addr) m),idx _ m⟩

def updateTable (h : Heap) (a : IncidentTable) (z : Job) (i : ℕ) :=
  setOwners h (a z.l) (a z.r) (a z.a) (a z.b) (z.owner i)

theorem JobTable.away (t : JobTable x h a (z::zs)) {k} (m : OutsideTable x a k) :
    (updateTable g a z i).lookup k = g.lookup k := by
  have sub := (t.jobs _ List.mem_cons_self).1
  exact setOwners_away (m _ (sub (by simp [Job.ends]))) (m _ (sub (by simp [Job.ends])))
    (m _ (sub (by simp [Job.ends]))) (m _ (sub (by simp [Job.ends])))

theorem JobTable.advance (t : JobTable x h a (z::zs))
    (same : ∀ k, Away x k → k ∈ h → k ≠ z.site.addr → g.lookup k = h.lookup k) :
    JobTable x (updateTable g a z i) (a.assign (z.owner i)) zs := by
  obtain ⟨_,_,idx,loc⟩ := t.jobs _ List.mem_cons_self
  refine ⟨?_,t.loc,t.index,fun _ m => t.jobs _ (.tail _ m)⟩
  intro v m
  obtain ⟨⟨r,lk,ptr,cut⟩,row⟩ := t.rows v m
  have rd := same _ (t.loc _ m).1 (Finmap.mem_of_lookup_eq_some lk)
    (fun e => loc (e ▸ List.mem_map_of_mem (f:=Loc.addr) m))
  have cell := (same _ (t.index _ m) (Finmap.mem_of_lookup_eq_some row) (idx _ m)).trans row
  exact ⟨⟨_,(t.away (t.loc _ m).2).trans (rd.trans lk),ptr,cut⟩,setOwners_read cell⟩

def assigned (a : IncidentTable) (zs : List Job) (ids : List ℕ) :=
  (zs.zip ids).foldl (fun t p => IncidentTable.assign t (p.1.owner p.2)) a

end DCH.Unified.Merger.DisjointCoreBack
