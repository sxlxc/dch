module

public import DCH.Unified.Merger.GuardWindowBridge.Guards
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Views
open SymbolicCreate PointerBridgeSearch PhysMergerWindow

structure Slice (h : Rows 10) where
  addr : ℕ → ℕ
  model : SymbolicBridgeSearch.SymSearchChain
  jumps : Links
  lo : ℕ
  n : ℕ
  stored : PtrChainStored h addr model jumps
  bound : lo + n ≤ model.length

def Slice.port {h : Rows 10} (s : Slice h) : Renew.Port := fun i =>
  if i = 0 then Tape.atNode s.addr s.model s.lo
  else if i = 10 then Tape.atNode s.addr s.model (s.lo+s.n) else .nil

def Slice.points {h : Rows 10} (s : Slice h) := Tape.points s.model s.lo s.n

structure Input where
  base : Rows 10
  vertices : Slice base
  markers : Slice base
  bands : List Gaps.Band
  top : Word
  records : Gaps.Records base top bands
  guards : List SymCutGuard
  start : Word
  src : Source base start guards

def Input.window (a : Input) : Renew.Window :=
  ⟨a.guards,a.markers.points,a.vertices.points,a.bands.flatMap Gaps.Band.gaps⟩
def Input.reg (a : Input) : Renew.Port := fun i => if i = 0 then a.start else .nil
def Input.band (a : Input) : Renew.Port := fun i => if i = 0 then a.top else .nil
def ports (w : Word) : Fin CreateRegs → Word := Function.update (fun _ => .nil) cInGuards w

structure Built (a : Input) (g : Rows 10) (w : Word) : Prop where
  count : g.keys.card = a.guards.length
  ready : Tape.Fenced a.vertices.port a.markers.port a.band (ports w) (g ∪ a.base) a.window a.base

theorem build (a : Input) {f : Rows 10} (inc : Seed.Contains a.base f) :
    ∃ t g, loop.Runs ⟨a.reg,f⟩ t (21*a.guards.length+1) (f.keys.card+a.guards.length) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Built a g (t.reg 6) := by
  have empty : Chain a.base ∅ (a.reg 6) [] := ⟨[],by simp,by simp,rfl,rfl,trivial⟩
  obtain ⟨t,g,run,eq,dis,⟨⟨ads,keys,nd,len,ptr,cells⟩⟩⟩ := loop_runs (s:=⟨a.reg,f⟩)
    a.src inc (by simp) (fun _ m => (Finmap.notMem_empty m).elim) empty rfl rfl
  rw [List.append_nil] at cells len
  have gap : g.Disjoint a.base := by
    intro i m k
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp k
    exact dis _ m (Finmap.mem_of_lookup_eq_some (inc _ _ lk))
  have top : ports (t.reg 6) cInGuards = Arena.front ads .nil := (Function.update_self ..).trans ptr
  refine ⟨t,g,run,eq,dis,by rw [keys,List.toFinset_card_of_nodup nd,len],
    ⟨g,ads,rfl,gap,keys,nd,len,?_,top,cells⟩,?_,?_,a.records.sweep⟩
  · rw [top];exact Renew.guardSpine cells
  · exact Tape.slice a.markers.stored a.markers.bound
  exact Tape.slice a.vertices.stored a.vertices.bound

def both := Banks.join loop loop 8
def size (a b : Input) := a.guards.length+b.guards.length

theorem both_runs (a b : Input) {f : Rows 10} (left : Seed.Contains a.base f)
    (right : Seed.Contains b.base f) :
    ∃ t g k, both.Runs (Banks.store a.reg b.reg f) t (21*size a b+3) (f.keys.card+size a b) ∧
      t.heap = k ∪ (g ∪ f) ∧ g.Disjoint f ∧ k.Disjoint (g ∪ f) ∧
      Built a g (t.reg (Fin.castAdd 16 6)) ∧ Built b k (t.reg (Banks.right 16 16 6)) := by
  obtain ⟨u,g,go,eq,dis,first⟩ := build a left
  have inc : Seed.Contains b.base u.heap := by
    intro i r lk
    rw [eq];exact under dis (right i r lk)
  obtain ⟨v,k,run,out,sep,second⟩ := build b inc
  have le : u.heap.keys.card ≤ f.keys.card+a.guards.length := go.output_size
  rw [eq] at out sep
  refine ⟨_,g,k,(Banks.runs 8 go run).mono (by unfold size;omega) (by unfold size;omega),
    out,dis,sep,?_,?_⟩
  · rw [Banks.left_reg];exact first
  rw [Banks.right_reg];exact second

end Views

end DCH.Unified.Merger.GuardWindowBridge
