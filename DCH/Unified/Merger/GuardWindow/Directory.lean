module

public import DCH.Unified.Merger.GuardWindow.SearchBatch
public import DCH.Merger.Machine.BridgeDirectory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Saved
open BridgeCode (savedPairs)
abbrev EdgeRow := BridgeCode.Saved

def Listing (h : Rows 10) : Word → List EdgeRow → Prop
  | p, [] => p = .nil
  | p, e::es => p = .ptr e.row ∧ ∃ (r : CertRefine.Row) (d : Bool),
    h.lookup e.row = some r ∧ r 0 = .ptr e.origin.addr ∧ r 1 = .ptr e.dest.addr ∧
    (r 2 = .nil ↔ d = false) ∧ e.directed d ∧ Listing h (r 3) es

variable {h g : Rows 10} {p b : Word} {es : List EdgeRow}

theorem Listing.path (ls : Listing h p es) : Spine 3 h p (es.map BridgeCode.Saved.row) := by
  induction es generalizing p with
  | nil => exact ls
  | cons e es ih =>
    obtain ⟨a,r,_,lk,_,_,_,_,rest⟩ := ls
    exact ⟨a,r,lk,ih rest⟩

theorem Listing.change (ls : Listing h p es)
    (same : ∀ e ∈ es, g.lookup e.row = h.lookup e.row) : Listing g p es := by
  induction es generalizing p with
  | nil => exact ls
  | cons e es ih =>
    obtain ⟨a,r,d,lk,x,y,t,dir,rest⟩ := ls
    exact ⟨a,r,d,(same _ List.mem_cons_self).trans lk,x,y,t,dir,
      ih rest (fun _ m => same _ (.tail _ m))⟩

theorem Listing.install (ls : Listing h p es) (nd : (es.map BridgeCode.Saved.row).Nodup)
    (live : ∀ e ∈ es, e.origin.addr ∈ h ∧ e.origin.addr ∉ es.map BridgeCode.Saved.row)
    (b : Word) : ∃ g z, Walk h p b g z es.length := by
  induction es generalizing h p b with
  | nil => change p = .nil at ls; exact ⟨h,b,ls.symm ▸ Walk.nil⟩
  | cons e es ih =>
    obtain ⟨rfl,r,d,lk,x,_,t,_,rest⟩ := ls
    obtain ⟨mem,ne⟩ := live e List.mem_cons_self
    obtain ⟨v,vh⟩ := Finmap.mem_iff.mp mem
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp nd
    let a : Cmd := ⟨e.row,e.origin.addr,d,r,v,x,t,fun eq => ne (by simp [eq])⟩
    have valid : a.Valid h := ⟨lk,vh⟩
    have next : Listing (a.edit h b) (a.row 3) es := by
      apply rest.change
      intro f m
      have ha : f.row ≠ a.cell := fun eq => apart (List.mem_map.mpr ⟨f,m,eq⟩)
      have hb : f.row ≠ a.src := fun eq => ne (.tail _ (List.mem_map.mpr ⟨f,m,eq⟩))
      rw [Cmd.edit,Finmap.lookup_insert_of_ne _ ha,Finmap.lookup_insert_of_ne _ hb]
    obtain ⟨g,z,walk⟩ := ih next tail (by
      intro f m
      obtain ⟨in_,sep⟩ := live f (.tail _ m)
      exact ⟨Finmap.mem_keys.mp ((Cmd.keys valid b).symm ▸ Finmap.mem_keys.mpr in_),
        fun j => sep (.tail _ j)⟩) (.ptr e.row)
    exact ⟨g,z,.cons (a:=a) valid walk⟩

structure Snapshot (a : Damage) (h : Rows 10) (p : Word) (es : List EdgeRow) : Prop where
  rows : Listing h p es
  unique : (es.map BridgeCode.Saved.row).Nodup
  pairs : savedPairs es = a.pairs
  distinct : (es.map BridgeCode.Saved.pair).Nodup
  sources : ∀ e ∈ es, e.origin.addr ∈ h ∧ e.origin.addr ∉ es.map BridgeCode.Saved.row

theorem Snapshot.bound {a : Damage} (snap : Snapshot a h p es) :
    a.bridges.card ≤ 6 ∧ es.length ≤ 12 := by
  have size := a.small
  rw [← snap.pairs,BridgeCode.savedPairs,List.toFinset_card_of_nodup snap.distinct,
    List.length_map] at size
  exact size

end Saved

theorem locate_saved {s : Mem} {l r : Word} {dir : ℕ} {row} {a : Damage} {es}
    (left : Incident s.heap false (s.reg 0) l) (right : Incident s.heap true (s.reg 6) r)
    (root : s.reg 9 = .ptr dir) (lk : s.heap.lookup dir = some row)
    (saved : Saved.Snapshot a s.heap (row 7) es) :
    ∃ t, locateGuardWindowRoutine.Runs s t 215 s.size ∧ t.heap = s.heap ∧
      t.reg 7 = l ∧ t.reg 0 = r ∧ Saved.Snapshot a t.heap (t.reg 5) es ∧
      a.bridges.card ≤ 6 ∧ es.length ≤ 12 ∧
      ∃ g z, Saved.Walk t.heap (t.reg 5) .nil g z es.length := by
  obtain ⟨t,go,eq,u,v,head,_⟩ := locateGuardWindowRoutine_runs left right root lk
  refine ⟨t,go,eq,u,v,?_⟩
  rw [eq,head]
  exact ⟨saved,saved.bound.1,saved.bound.2,saved.rows.install saved.unique saved.sources _⟩

end DCH.Unified.Merger.GuardWindow
