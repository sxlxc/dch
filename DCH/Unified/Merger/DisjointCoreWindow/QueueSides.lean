module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedRewire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open WindowQueue (Rows build build_runs Linked)
open Cursor (keys)
variable {x : Data} {r : ℕ} {s t : Store R_win 10} {h g f old : Heap}

def queueSides : Routine R_win 10 := .seq (win 8) queueHeadersRoutine routine

structure Routed (x : Data) (s t : Store R_win 10) (h g : Heap) (zs : List SiteData) : Prop where
  order : zs.Perm (queueSites x s)
  log : Rewired h g zs
  heads : ∀ d, t.reg (win (head d)) = front ((side zs d).map SiteData.addr)
  small : (side zs false).length + (side zs true).length ≤ 32
  unique : ((side zs false ++ side zs true).flatMap keys).Nodup
  hull : t.reg (win 20) = s.reg (win 20) ∧ t.reg (win 21) = s.reg (win 21)
  saved : t.reg (win 19) = s.reg (win 19)
  reserve : archiveReserve (exterior s (x.archive false)) +
    archiveReserve (exterior s (x.archive true)) +
    archiveReserve (side zs false) + archiveReserve (side zs true) = x.reserve

theorem queueSides_runs (input : QueueInput x s h) (part : Split s.heap h f)
    (graph : Graph x r old) :
    ∃ t g zs, queueSides.Runs s t 3211 s.size ∧ Split t.heap g f ∧ Routed x s t h g zs := by
  obtain ⟨y,k,zs,run,sp,log,perm,rows,hd,save⟩ := build_runs input part
  let ext := s.extra (R:=124) (K:=spare)
  let v : Store R_win 10 := y.extend ext
  have call := ((build sitePorts).toRoutine 0).bank_runs ext run
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  have eq : windowBank v = y := Store.base_extend ..
  have small : zs.length ≤ 32 := by
    rw [perm.length_eq,queueSites,List.length_map];exact extracted_length graph s
  have first : v.reg (win 1) = front (zs.map SiteData.addr) := by
    change (windowBank v).reg 1 = _;rw [eq];exact hd
  obtain ⟨t,g,go,final,post⟩ := routine_runs (s:=v) sp (blank_iff.mpr rows)
    (Cursor.queue_unique graph perm) small first
  have after := post.rewired rows
  have keep : ArchivePath.keep (windowBank s) (windowBank v) := by rw [eq];exact save
  refine ⟨t,g,zs,(Routine.seq_runs (win 8) call go).mono le_rfl (max_le le_rfl call.output_size),
    final,perm,⟨after.keys.trans log.keys,fun i m => (after.away i m).trans (log.away i m),
    ?_,after.newRows⟩,post.heads,post.small,post.unique,
    ⟨post.hull.1.trans (keep 20 (by decide)),post.hull.2.trans (keep 21 (by decide))⟩,
    post.saved.trans (keep 19 (by decide)),?_⟩
  · intro i m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,u,rd⟩ := (input.rows z (perm.subset mz)).header
    exact ⟨z,l,u,.nil,rd⟩
  have eq : archiveReserve zs = archiveReserve (queueSites x s) := (perm.map siteReserve).sum_eq
  rw [Nat.add_assoc _ (archiveReserve (side zs false)),side_reserve,eq]
  exact reserve_split ..

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
