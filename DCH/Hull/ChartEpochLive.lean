module

public import DCH.Hull.ChartEpochPrepend
public import DCH.Machine.ArenaCoverage
import Mathlib.Tactic

/-! Apply the roster routines to either actual tagged round. The list
returned in register zero is exactly the next scan. Register three
continues to name every row to reclaim at the next rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame RecordFields Arena Parametric Kinetic Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {hp : VerticalHeap H D}
  {j : ℕ} {a : Tagged hs hp j} {h frame : Rows 6}

structure Image (a : Tagged hs hp j) where
  values : Value
  links : Extra 2
  live : List ℕ
  all_ : List ℕ
  scan : live.map values=a.data.scan.ret

structure Stored (h : Rows 6) (s : Mem) (v : Image a) (scope : Option (Finset ℕ) := none) : Prop where
  roster : At h v.values v.links v.live
  release : SpineAt (F:=4) 5 h v.all_
  unique : v.all_.Nodup
  cover : Arena.covered scope v.all_.toFinset=h.keys
  first : s.reg 0=front v.live .nil
  chain : s.reg 3=front v.all_ .nil

theorem Stored.entries {s : Mem} {v : Image a} (ok : Stored h s v) :
    Entries h (s.reg 0) a.data.scan.ret := by
  rw [ok.first,←v.scan]
  exact ok.roster.entries

theorem Stored.header {K : ℕ} {s : Mem} {v : Image a} (ok : Stored h s v)
    (hdr : Header K) (regs : Fin K → Word) (level : Header.Level (regs hdr.level) j)
    (count : Header.Count (regs hdr.live) a.data.scan.ret.length)
    (points : regs hdr.points=s.reg 0) (arena : regs hdr.arena=s.reg 3) :
    hdr.Stored j a.data.scan.ret ⟨regs,h⟩ :=
  ⟨level,count,by change Entries h (regs hdr.points) _;rw [points];exact ok.entries,
    v.all_,ok.release,ok.unique,ok.cover,arena.trans ok.chain⟩

variable {scope : Option (Finset ℕ)}

theorem add (s : Mem) (p : Point) {v : Image a} (big room fresh)
    (union : s.heap=h ∪ frame) (dis : h.Disjoint frame) (ok : Stored h s v scope)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃(t : Mem) (k : Rows 6) (z : Image (a.add p big room fresh).ret),push.Runs s t 22 (s.size+1) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Stored k t z scope ∧
      z.live=address s::v.live ∧ z.all_=address s::v.all_ ∧
      z.values=Function.update v.values (address s) p ∧ t.reg 6=.ptr (address s) ∧
      (∃r,k.lookup (address s)=some r ∧ r 4=s.reg 4) ∧
      ∀i,i∉z.live → k.lookup i=h.lookup i := by
  let i := address s
  let row_ := row p (front v.live .nil) (s.reg 4) (s.reg 3)
  let k := linked h i row_ v.live
  obtain ⟨t,run,heap,hd,ar,loc,free,away,same,after⟩ :=
    push_runs s p union ok.roster ok.first x y
  have new_ : i∉v.live := fun hit => free (ok.roster.rows.allocated hit)
  have newAll : i∉v.all_ := by
    intro hit
    have held : i∈h.keys := ok.cover ▸ Arena.covered_subset scope _ (List.mem_toFinset.mpr hit)
    exact free held
  have order : (i::v.live).map (Function.update v.values i p)=
      (a.add p big room fresh).ret.data.scan.ret := by
    rw [add_scan,←v.scan,List.map_cons,Function.update_self]
    congr 1
    exact List.map_congr_left fun r hr => Function.update_of_ne (fun eq : r=i => new_ (eq ▸ hr)) ..
  let z : Image (a.add p big room fresh).ret :=
    ⟨_,inserted v.links v.live i,i::v.live,i::v.all_,order⟩
  have old : SpineAt (F:=4) 5 (h.insert i row_) v.all_ := by
    have path := ok.release
    generalize v.all_=ys at newAll path ⊢
    induction ys with
    | nil => trivial
    | cons b ys ih =>
      obtain ⟨⟨r,rd,link⟩,tail⟩ := path
      obtain ⟨ne,no⟩ := not_or.mp (mt List.mem_cons.mpr newAll)
      exact ⟨⟨r,(Finmap.lookup_insert_of_ne _ (Ne.symm ne)).trans rd,link⟩,ih no tail⟩
  have dirty : (h.insert i row_).Disjoint frame := by
    intro r hr
    rcases Finmap.mem_insert.mp hr with rfl|in_
    · exact away
    · exact dis _ in_
  have chain : SpineAt (F:=4) 5 (h.insert i row_) z.all_ :=
    ⟨⟨row_,Finmap.lookup_insert _,ok.chain⟩,old⟩
  refine ⟨t,k,z,run,heap,same.disjoint dirty,
    ⟨after,same.spine chain,List.nodup_cons.mpr ⟨newAll,ok.unique⟩,?_,hd,ar⟩,
    rfl,rfl,rfl,loc,?_,?_⟩
  · change Arena.covered scope (i::v.all_).toFinset=k.keys
    rw [same.keys,List.toFinset_cons,Arena.covered_insert,ok.cover]
    ext; simp [Finmap.mem_keys,i]
  · obtain ⟨r,rd,_,_,owner,_⟩ := same.kept _ _ (Finmap.lookup_insert _)
    exact ⟨r,rd,owner⟩
  · intro r miss
    exact (same.outside _ miss).trans (Finmap.lookup_insert_of_ne _
      (fun eq => miss (eq.symm ▸ List.mem_cons_self)))

theorem erase (s : Mem) (p : Point) {v : Image a} (big member)
    (union : s.heap=h ∪ frame) (dis : h.Disjoint frame) (ok : Stored h s v scope)
    {i : ℕ} (live : i∈v.live) (value : v.values i=p) (victim : s.reg 6=.ptr i) :
    ∃(t : Mem) (k : Rows 6) (z : Image (a.erase p big member).ret), (splice.code 7).Runs s t 15 s.size ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Stored k t z scope ∧ z.live=v.live.erase i ∧
      z.all_=v.all_ ∧ z.values=v.values ∧ Changed h k v.live := by
  obtain ⟨pre,post,cut⟩ := List.append_of_mem live
  have roster := ok.roster
  have first := ok.first
  rw [cut] at roster first
  obtain ⟨t,run,heap,head,held,same,next⟩ := splice_runs s union roster first victim
  have nd := a.data.scan_ok.1
  rw [←v.scan,cut,List.map_append,List.map_cons,value] at nd
  have ne : p∉pre.map v.values := fun hit =>
    (List.nodup_append.mp nd).2.2 p hit p List.mem_cons_self rfl
  have miss : i∉pre := fun hit => ne (List.mem_map.mpr ⟨i,hit,value⟩)
  have order : (pre++post).map v.values=(a.erase p big member).ret.data.scan.ret := by
    rw [erase_scan,←v.scan,cut,List.map_append,List.map_append,List.map_cons,value,
      List.erase_append_right _ ne,List.erase_cons_head]
  let z : Image (a.erase p big member).ret :=
    ⟨_,unlinked v.links pre post,pre++post,v.all_,order⟩
  refine ⟨t,_,z,run,heap,same.disjoint dis,
    ⟨next,same.spine ok.release,ok.unique,ok.cover.trans same.keys.symm,head,held.trans ok.chain⟩,
    ?_,rfl,rfl,?_⟩
  · rw [cut,List.erase_append_right _ miss,List.erase_cons_head]
  · rw [cut];exact same

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
