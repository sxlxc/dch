module

public import DCH.Unified.Merger.MergerBands.Reclaim
public import DCH.Unified.Merger.MergerBands.Stages
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Renew
open SymbolicCreate
abbrev Machine := Store CreateRegs 10

def release : List Slot → Routine CreateRegs 10
  | [] => Routine.skip _ _
  | (i,f)::rest => .seq cGuard (sweepListRoutine f (cReg i)) (release rest)

private theorem spine {f : Fin 10} {h : Rows 10} {w : Word} {xs : List ℕ}
    (a : Spine f h w xs) : w = Arena.front xs .nil ∧ Arena.SpineAt (F:=8) f h xs := by
  induction xs generalizing w with
  | nil => exact ⟨a,trivial⟩
  | cons i xs ih =>
    obtain ⟨e,r,l,tail⟩ := a
    exact ⟨e,⟨r,l,(ih tail).1⟩,(ih tail).2⟩

theorem release_runs {ls : List Slot} {a frame : Rows 10} {heads : Row}
    (s : Machine) (blocks : Blocks heads ls a)
    (heap : s.heap = a ∪ frame) (sep : a.Disjoint frame)
    (ports : ∀ slot ∈ ls, s.reg (cReg slot.1) = heads slot.1) :
    ∃ t, (release ls).Runs s t (4*a.keys.card+7*ls.length) s.size ∧
      t.heap = frame ∧ ∀ i, t.reg (cReg i) = s.reg (cReg i) := by
  induction blocks generalizing s with
  | nil =>
    exact ⟨s,(Routine.skip_runs s).mono (Nat.zero_le _) le_rfl,by simpa using heap,fun _ => rfl⟩
  | @cons i f rest a b ads dis keys nd path _ ih =>
    obtain ⟨da,db⟩ := rows_disjoint_union_left.mp sep
    have eq := heap.trans (rows_union_assoc ..)
    obtain ⟨first,links⟩ := spine (h:=s.heap) (path.mono (fun j m => by
      rw [eq,Finmap.lookup_union_left (Finmap.mem_keys.mp (path.mem_keys _ m))]))
    obtain ⟨v,free,hv,keep⟩ := sweepListRoutine_runs f (cReg i) s ads nd links
      ((ports (i,f) List.mem_cons_self).trans first)
    rw [eq,clearedRows_union_left keys (rows_disjoint_union_right.mpr ⟨dis,da⟩)] at hv
    obtain ⟨t,go,out,save⟩ := ih v hv db
      (fun z m => (keep _).trans (ports z (.tail _ m)))
    have le := free.output_size
    refine ⟨t,(Routine.seq_runs cGuard free go).mono ?_ (by omega),out,
      fun j => (save j).trans (keep j)⟩
    rw [rows_union_card dis,keys,List.toFinset_card_of_nodup nd,List.length_cons]
    omega

structure Window where
  guards : List SymCutGuard
  markers : List TaggedPoint
  vertices : List TaggedPoint
  gaps : List SymGap

def Window.size (w : Window) :=
  w.guards.length + w.markers.length + w.vertices.length + w.gaps.length

def Window.result (w : Window) := symCreate w.guards w.markers w.vertices w.gaps

def inputs : List Slot := [(3,2),(0,3),(1,2),(2,2)]

structure Ready (s : Machine) (w : Window) (base : Rows 10) : Prop where
  scratch : ∃ a, s.heap = a ∪ base ∧ a.Disjoint base ∧ a.keys.card = w.size ∧
    Blocks (fun i => s.reg (cReg i)) inputs a
  guards : ∃ as_, s.reg cInGuards = Arena.front as_ .nil ∧ GuardCells base s.heap w.guards as_
  markers : ∃ as_, s.reg cInMarkers = Arena.front as_ .nil ∧ PtCells base s.heap w.markers as_
  vertices : ∃ as_, s.reg cInVertices = Arena.front as_ .nil ∧ PtCells base s.heap w.vertices as_
  gaps : ∃ as_, s.reg cInGaps = Arena.front as_ .nil ∧ GapCells base s.heap w.gaps as_

structure Installed (t : Machine) (w : Window) (base a b : Rows 10) : Prop where
  heap : t.heap = a ∪ b ∪ base
  apart : a.Disjoint b
  sep : (a ∪ b).Disjoint base
  guards : ∃ ads, a.keys = ads.toFinset ∧ ads.Nodup ∧
    a.keys.card = w.result.1.length ∧ a.keys.card ≤ w.guards.length ∧
    SymGuardList t.heap (t.reg cOutSaved) w.result.1 ads ∧
    GuardCells base a w.result.1 ads
  shortcuts : ∃ ads, b.keys = ads.toFinset ∧ ads.Nodup ∧
    b.keys.card = w.result.2.length ∧ b.keys.card ≤ w.gaps.length ∧
    SymShortcutList t.heap (t.reg cOutFresh) w.result.2 ads ∧
    ShortcutCells base b w.result.2 ads

def routine : Routine CreateRegs 10 := .seq cGuard createShortcutsRoutine (release inputs)
def clock := createShortcutsUnitClock + 30

theorem routine_runs {s : Machine} {w : Window} {base : Rows 10} (ready : Ready s w base) :
    ∃ t a b, routine.Runs s t ((w.size+1)*clock) (s.size+2*w.size) ∧ Installed t w base a b := by
  obtain ⟨⟨g,hg,dg,len,blocks⟩,⟨ga,guards⟩,⟨ma,markers⟩,⟨va,vertices⟩,⟨da,gaps⟩⟩ := ready
  have inc : HeapSub base s.heap := by rw [hg];exact heapSub_union_right dg
  obtain ⟨u,a,b,xs,ys,run,hu,dab,ha,hb,ka,na,sa,la,kb,nb,sb,lb,first,ac,second,bc,
    pg,pm,pv,pd⟩ := stages base s.heap inc _ ga _ ma _ va _ da s rfl guards markers vertices gaps
  have dis := rows_disjoint_union_left.mpr ⟨ha,hb⟩
  rw [hg,rows_disjoint_union_right] at dis
  have eq : u.heap = g ∪ (a ∪ b ∪ base) := by
    rw [hu,hg,← rows_union_assoc,rows_union_comm dis.1,rows_union_assoc]
  have ports : ∀ slot ∈ inputs, u.reg (cReg slot.1) = s.reg (cReg slot.1) := by
    intro slot m
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact pd
    · exact pg
    · exact pm
    exact pv
  obtain ⟨t,free,out,keep⟩ := release_runs u blocks eq
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dis.1,dg⟩) ports
  have sub : HeapSub base t.heap := by rw [out];exact heapSub_union_right dis.2
  have left : HeapSub a t.heap := by rw [out];exact (heapSub_union_left a b).trans (heapSub_union_left _ _)
  have right : HeapSub b t.heap := by rw [out];exact (heapSub_union_right dab).trans (heapSub_union_left _ _)
  have sz := run.output_size
  refine ⟨t,a,b,(Routine.seq_runs cGuard run free).mono ?_ ?_,out,dab,dis.2,
    ⟨xs,ka,na,sa,la,⟨(keep 4).trans first,ac.mono sub left⟩,ac⟩,
    ⟨ys,kb,nb,sb,lb,⟨(keep 5).trans second,bc.mono sub right⟩,bc⟩⟩
  · rw [clock,Nat.mul_add,len,show inputs.length = 4 from rfl]
    unfold Window.size
    omega
  unfold Window.size
  omega

end Renew
end DCH.Unified.Merger.MergerBands
