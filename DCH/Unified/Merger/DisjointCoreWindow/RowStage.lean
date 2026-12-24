module
public import DCH.Unified.Merger.DisjointCoreWindow.Demote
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

def editRows (flip : Bool) : Routine 35 10 :=
  if flip then demote.toRoutine 8 else replaceRows

def editRowsRoutine (flip : Bool) : Routine R_win 10 := ((editRows flip).bank 89).bank spare

structure EditedRows (D : Directory) (xs : List Point) (flip : Bool) (a : Anchors) (u : IncidentRec)
    (h f : Heap) (s t : Wide) : Prop where
  ports : SavedPorts a s t
  result : if flip then ∃ q, h.lookup a.pivot.node = some q ∧
    Split t.heap (lowerRows h a.pivot q) f ∧ PivotRows (lowerAnchors a) u (lowerRows h a.pivot q) ∧
    t.heap.keys = s.heap.keys else Replaced D xs a u h f s t

variable {s : Wide} {a : Anchors} {u : IncidentRec} {h f : Heap} {flip b : Bool}
  {K : Finset Point} {p : Point} {D : Directory} {xs : List Point}

theorem editRows_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) (pt : a.pivot.point = real K b p)
    (input : Supplied D f (s.reg 30) flip xs) :
    ∃ t, (editRows flip).Runs s t (96*xs.length+66) (s.size+4*xs.length) ∧
      EditedRows D xs flip a u h f s t := by
  cases flip
  · obtain ⟨t,run,out⟩ := replaceRows_runs rd sp node input
    exact ⟨t,run,out.ports,out⟩
  obtain ⟨t,q,run,ports,rd,part,next_,keys⟩ := demote_runs rd sp node pt
  exact ⟨t,run.mono (by omega) (Nat.le_add_right ..),ports,q,rd,part,next_,keys⟩

theorem editRowsRoutine_runs {v : Store R_win 10} (rd : PivotRows a u h)
    (sp : Split v.heap h f) (node : (mainBank v).reg 16 = .ptr a.pivot.node)
    (pt : a.pivot.point = real K b p) (input : Supplied D f ((mainBank v).reg 30) flip xs) :
    ∃ t, (editRowsRoutine flip).Runs v t (96*xs.length+66) (v.size+4*xs.length) ∧
      EditedRows D xs flip a u h f (mainBank v) (mainBank t) ∧
      (detailBank t).reg = (detailBank v).reg := by
  obtain ⟨y,go,out⟩ := editRows_runs rd sp node pt input
  let extra := (detailBank v).reg
  have run := (editRows flip).bank_runs extra go
  rw [show (mainBank v).extend extra = windowBank v from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := v.extra (R:=124) (K:=spare)
  have call := ((editRows flip).bank 89).bank_runs ext run
  rw [show (windowBank v).extend ext = v from Store.extend_base _] at call
  refine ⟨_,call,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact out
  unfold detailBank rightStore windowBank
  rw [Store.base_extend]
  funext i
  exact MergerBands.Banks.right_reg y.reg extra y.heap i

theorem supplied_frame {saved : Heap} {w : Word} (sep : saved.Disjoint f)
    (input : Supplied D f w flip xs) : Supplied D (saved ∪ f) w flip xs := by
  intro low
  obtain ⟨ids,pkt,dir⟩ := input low
  have sub : SymbolicCreate.HeapSub f (saved ∪ f) := fun _ _ => TieBookWrapper.rightRead sep
  exact ⟨ids,InitLane.packet_keep sub pkt,InitLane.dir_keep sub dir⟩

end DCH.Unified.Merger.DisjointCoreWindow
