module
public import DCH.Unified.Merger.DisjointCoreWindow.PublishRouted
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeHead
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

open TaggedLane
open FingerTree24Mut (Step)
open Cursor (ranges Valid)

open Cursor (keys Published)
open WindowQueue (Rows)
open CutList

variable {s t v : Store R_win 10} {h g f : Heap} {zs : List SiteData} {b d : Bool}
  {ws : Bool → Interval} {x : Data}

def writeRouted (b : Bool) := ((publishRouted b).toRoutine 8).bank spare

theorem writeRouted_runs (sp : Split s.heap h f) (rows : ∀ d, Rows h (side zs d))
    (nd : ((side zs false ++ side zs true).flatMap keys).Nodup)
    (small : (side zs false).length + (side zs true).length ≤ 32)
    (heads : ∀ d, s.reg (win (head d)) = front ((side zs d).map SiteData.addr))
    (rd : Both (windowBank s) b ws) :
    ∃ t g, (writeRouted b).Runs s t 3199 s.size ∧ Split t.heap g f ∧
      Partitioned s t h g zs (table ws) := by
  obtain ⟨y,g,ev,part,sz,pub,away,hd,keep⟩ := publishRouted_exec sp rows nd small heads rd
  have go := (Step.sound _ 8 ev).1
  have time : (fetchBoth b).cost = 43 := by cases b <;> decide
  have room : (fetchBoth b).allocs = 0 := by cases b <;> decide
  have cost : (publishRouted b).cost = 3199 := by
    simp [publishRouted,Step.seqList,Step.cost,Cursor.start,(Cursor.budget 32).1,time]
  have space : (publishRouted b).allocs = 0 := by
    simp [publishRouted,Step.seqList,Step.allocs,Cursor.start,(Cursor.budget 32).2,room]
  rw [cost,space,Nat.add_zero] at go
  let ext := s.extra (R:=124) (K:=spare)
  have call := ((publishRouted b).toRoutine 8).bank_runs ext go
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  have bank (i : Port) : (y.extend ext).reg (win i) = y.reg i := by simp [win,Store.extend]
  refine ⟨_,g,call,part,sz,pub,away,fun d => (bank _).trans (hd d),
    (bank _).trans (keep 19 (by decide) (by decide)),
    ⟨(bank _).trans (keep 20 (by decide) (by decide)),(bank _).trans (keep 21 (by decide) (by decide))⟩,
    small,nd⟩

def deliverRouted (b d : Bool) : Routine R_win 10 :=
  .seq (win 8) (writeRouted b) (activate d)

theorem deliverRouted_runs (sp : Split t.heap g f) (route : Routed x v t h g zs)
    (hp : s.heap = t.heap) (heads : ∀ e, s.reg (win (head e)) = t.reg (win (head e)))
    (rd : Both (windowBank s) b ws) (d : Bool) :
    ∃ y k, (deliverRouted b d).Runs s y 3233 s.size ∧ Split y.heap k f ∧
      k.keys = g.keys ∧ Delivered s y g k zs ws d := by
  obtain ⟨u,k,go,part,res⟩ := writeRouted_runs (hp.symm ▸ sp) route.log.newRows
    route.unique route.small (fun e => (heads e).trans (route.heads e)) rd
  obtain ⟨y,init,eq,active⟩ := activate_runs res.heads d
  refine ⟨y,k,(Routine.seq_runs (win 8) go init).mono le_rfl (max_le le_rfl go.output_size),
    eq.symm ▸ part,res.keys_eq,⟨?_,res.away,res.rows,?_,res.small,res.unique,?_,?_,
      ⟨u,eq.symm,active⟩,activate_runs active.heads (!d)⟩⟩
  · rw [eq,part.eq,hp,sp.eq,Finmap.keys_union,res.keys_eq,Finmap.keys_union]
  · intro e z m
    have read := published_at (res.rows e) m
    rw [(uniform m).1] at read
    exact read
  · exact active.ready.directory.trans res.saved
  exact ⟨active.ready.hull.1.trans res.hull.1,active.ready.hull.2.trans res.hull.2⟩

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
