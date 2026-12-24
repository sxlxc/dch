module

public import DCH.Unified.Merger.DirectLinks.Bridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

/-- Registers 16–29 survive both low-bank mutations. They retain the
pre-edit boundary even if the public shell switches sides. -/
structure Window (h : Rows 10) (pub root : ℕ) (packet : Word) (a : Site) (ls rs : List ℕ)
    (s : State) : Prop where
  shell : s.reg 16 = .ptr pub
  packetHead : s.reg 17 = packet
  core : s.reg 18 = .ptr root
  edited : s.reg 19 = .ptr a.addr
  twin : s.reg 20 = fieldAt h a.addr 4
  prevNode : s.reg 21 = fieldAt h a.addr 3
  nextNode : s.reg 22 = fieldAt h a.addr 1
  node : s.reg 23 = .ptr a.node
  splitterLeaf : s.reg 24 = .ptr a.leaf
  ownerShortcut : s.reg 25 = fieldAt h a.addr 7
  hullPrev : s.reg 26 = fieldAt h pub 8
  hullNext : s.reg 27 = fieldAt h pub 9
  bypassPrev : s.reg 28 = Search.back ls
  bypassNext : s.reg 29 = Search.front rs

variable {d : Directory} {dir : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h chain rest f : Rows 10} {root pub : ℕ} {xs ys : List Site} {s u : State} {a : Site}
  {ls rs : List ℕ} {L : List Point} {pkt : Word}

theorem Window.bank (w : Window h pub root pkt a ls rs s) (v : Mem) :
    Window h pub root pkt a ls rs (v.extend (s.extra (R:=16) (K:=64))) := by
  have hi (i : Fin 64) : (v.extend (s.extra (R:=16) (K:=64))).reg (Fin.natAdd 16 i) =
      s.reg (Fin.natAdd 16 i) := by simp [Store.extend,Store.extra]
  exact ⟨(hi 0).trans w.shell,(hi 1).trans w.packetHead,(hi 2).trans w.core,
    (hi 3).trans w.edited,(hi 4).trans w.twin,(hi 5).trans w.prevNode,(hi 6).trans w.nextNode,
    (hi 7).trans w.node,(hi 8).trans w.splitterLeaf,(hi 9).trans w.ownerShortcut,
    (hi 10).trans w.hullPrev,(hi 11).trans w.hullNext,(hi 12).trans w.bypassPrev,
    (hi 13).trans w.bypassNext⟩

theorem capture_runs (view : View d dir I loc side h root xs ys)
    (gap : Gap I side a.point L chain a.node ls rs) (split : h = chain ∪ rest)
    (sel : Selected s u root a) (heap : s.heap = h ∪ f) (cur : s.reg 0 = .ptr pub)
    (read : ∃ r, h.lookup pub = some r) (ma : a ∈ xs) :
    ∃ t, (capture.toRoutine 8).Runs u t 21 u.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr a.node ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      Window h pub root (s.reg 1) a ls rs t := by
  obtain ⟨r,_,lk,_⟩ := view.rows a (List.mem_append_left _ ma)
  obtain ⟨v,rd⟩ := read
  obtain ⟨_,z,k,pr,nx⟩ := gap.node
  have more : h.lookup a.node = some z := by
    rw [split,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some k),k]
  have inc : Seed.Contains h u.heap := fun _ _ l => by
    rw [sel.heap,heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]
  have node := (view.x.2 a ma).2.1
  have leaf := (view.x.2 a ma).2.2.1
  rw [at_read lk] at node leaf
  let t := ((((((((((u.put 20 (r 4)).put 21 (r 3)).put 22 (r 1)).put 23 (.ptr a.node)).put
      24 (.ptr a.leaf)).put 25 (r 7)).put 26 (v 8)).put 27 (v 9)).put
      28 (Search.back ls)).put 29 (Search.front rs)).put 0 (.ptr a.node)
  have ev : capture.exec u = some t := by
    simp +decide [capture,Step.seqList,Step.exec,Store.put,t,sel.cur,inc _ _ lk,node,leaf,
      sel.zero,cur,inc _ _ rd,inc _ _ more,pr,nx]
  refine ⟨t,(Step.sound _ _ ev).1,sel.heap,rfl,sel.one,sel.rootPtr,?_
    ⟩
  exact ⟨sel.pubAddr.trans cur,sel.packet,sel.core,sel.cur,(at_read lk _).symm,
    (at_read lk _).symm,(at_read lk _).symm,rfl,rfl,(at_read lk _).symm,
    (at_read rd _).symm,(at_read rd _).symm,rfl,rfl⟩

end DCH.Unified.Merger.DirectLinks
