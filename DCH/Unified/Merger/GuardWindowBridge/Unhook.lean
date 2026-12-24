module

public import DCH.Unified.Merger.GuardWindow.Directory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Removal
abbrev Entry := BridgeCode.Saved

def handle (x : Option Entry) := (x.map (fun e => Word.ptr e.row)).getD .nil

def Raw (h : Rows 10) (e : Entry) : Prop :=
  ∃ (r : CertRefine.Row) (d : Bool), h.lookup e.row = some r ∧
    r 0 = .ptr e.origin.addr ∧ r 1 = .ptr e.dest.addr ∧
    (r 2 = .nil ↔ d = false) ∧ e.directed d

def ids (es : List Entry) := es.map BridgeCode.Saved.row

def link (i : Fin 16) : Step 16 10 :=
  .ifEq i 8 .skip (.seq (.write i 3 6) (.copy i 6))

theorem link_exec {s : Mem} {x : Option Entry} {es : List Entry} {i : Fin 16}
    (raw : ∀ e ∈ x, Raw s.heap e) (ptr : s.reg i = handle x)
    (nil : s.reg 8 = .nil) (ls : Saved.Listing s.heap (s.reg 6) es)
    (nd : (ids (x.toList++es)).Nodup) :
    ∃ t, (link i).exec s = some t ∧ t.heap.keys = s.heap.keys ∧
      (∀ j ∉ ids x.toList, t.heap.lookup j = s.heap.lookup j) ∧
      (∀ k, k ≠ 6 → t.reg k = s.reg k) ∧
      Saved.Listing t.heap (t.reg 6) (x.toList++es) := by
  cases x with
  | none =>
    exact ⟨s,by simp [link,Step.exec,ptr,handle,nil],rfl,fun _ _ => rfl,fun _ _ => rfl,ls⟩
  | some e =>
    obtain ⟨r,d,lk,a,b,c,l⟩ := raw e rfl
    let v := Function.update r 3 (s.reg 6)
    let t : Mem := ⟨(s.put 6 (.ptr e.row)).reg,s.heap.insert e.row v⟩
    have sep := (List.nodup_cons.mp nd).1
    refine ⟨t,by simp [link,Step.exec,ptr,handle,nil,lk,t,Store.put,v],
      by change (s.heap.insert e.row v).keys = _; rw [keys_insert_eq,
        Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)],?_,?_,
      by simp [t,Store.put],v,d,Finmap.lookup_insert _,?_,?_,?_,l,?_⟩
    · intro j m
      exact Finmap.lookup_insert_of_ne _ (fun eq => m (by simp [ids,eq]))
    · intro k ne; simp [t,Store.put,ne]
    · simp +decide [v,a]
    · simp +decide [v,b]
    · simp +decide [v,c]
    rw [show v 3 = s.reg 6 from Function.update_self ..]
    exact ls.change fun y m => Finmap.lookup_insert_of_ne _
      (fun eq => sep (List.mem_map.mpr ⟨y,m,eq⟩))

structure Bridge where
  addr : ℕ
  edge : RemoveBridges.Edge
  a : Option Entry
  b : Option Entry

def Bridge.entries (x : Bridge) := x.b.toList ++ x.a.toList

structure Site where
  addr : ℕ
  owner : Option Bridge

def pick (a : Damage) (x : Site) : Option Bridge :=
  x.owner.filter (fun b => decide (b.edge ∈ a.bridges))

def emitted (a : Damage) (x : Site) := (pick a x).toList.flatMap Bridge.entries
def shells (a : Damage) (x : Site) := (pick a x).toList.map Bridge.addr
def block (x : Site) := x.addr :: x.owner.toList.flatMap (fun b => b.addr :: ids b.entries)
def first (z : Word) (xs : List Site) := Arena.front (xs.map Site.addr) z

/-- The loss bit belongs to the old equality incidence. The two endpoint
tests use locator identity, including on surviving equalities. -/
def Stored (a : Damage) (h : Rows 10) (p : Word) (x : Site) (next : Word) :=
  ∃ r, h.lookup x.addr = some r ∧ r 9 = next ∧
    match x.owner with
    | none => r 6 = .nil
    | some b => ∃ v, r 6 = .ptr b.addr ∧ h.lookup b.addr = some v ∧
      (v 0 = p ↔ b.edge.1 = a.removed) ∧ (v 1 = p ↔ b.edge.2 = a.removed) ∧
      (b.edge.1 = a.removed ∨ b.edge.2 = a.removed → b.edge ∈ a.incident) ∧
      (r 7 ≠ .nil ↔ b.edge ∈ a.lost.image a.partner) ∧
      v 2 = handle b.a ∧ v 3 = handle b.b ∧ ∀ e ∈ b.entries, Raw h e

def retire : Step 16 10 := .seqList [
  .read 1 2 4,.read 1 3 5,.free 1,.write 0 6 8]
def keep : Step 16 10 := .seq (.clear 4) (.clear 5)
def test : Step 16 10 := .seqList [.read 1 0 2,.read 1 1 3,.read 0 7 7,
  .ifEq 2 11 retire (.ifEq 3 11 retire (.ifEq 7 8 keep retire))]
def detach : Step 16 10 := .seqList [.read 0 6 1,.ifEq 1 8 keep test,.read 0 9 0]

end Removal

end DCH.Unified.Merger.GuardWindowBridge
