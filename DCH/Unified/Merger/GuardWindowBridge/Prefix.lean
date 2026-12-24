module

public import DCH.Unified.Merger.GuardWindowBridge.Forward
public import DCH.Unified.Merger.GuardWindowBridge.Certified
public import DCH.Unified.Merger.DirectLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Prefix
open DirectLinks (DirectLocatorInv LocalEdit Located directSpliceRoutine)
open MergerCharges

variable {d : Directory} {dir phi : ℕ} {loc : LocatorTable} {I : Inputs}
    {side : Bool} {p : Point} {L : List Point} {s : MergerReplace.State} {h frame : Rows 10}
local notation "J" => I.replace side p L
local notation "M" => 1 + List.length (Inputs.left I) + List.length (Inputs.right I) + List.length L

structure Input (d : Directory) (dir phi : ℕ) (I : Inputs) (loc : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (s : MergerReplace.State) (h frame : Rows 10) : Prop where
  rep : DirectLocatorInv d dir I loc phi h
  edit : LegalReplace I side p L
  changed : p ∉ L
  heap : s.heap = h ∪ frame
  sep : h.Disjoint frame
  stored : DirStored10 d frame (I.points ∪ L.toFinset)
  root : s.reg 9 = .ptr dir
  cursor : s.reg 0 = .ptr (loc.locate p)
  packet : ∃ ids, Packet10 d frame (s.reg 1) L ids

structure Cut (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (s u : MergerReplace.State) (h f : Rows 10) : Prop where
  out : LocalEdit d dir I loc side p L h f (s.reg 1) u
  table : Located d I (I.replace side p L) loc u.heap
  anchors : ∃ l r, I.visible = l ++ p :: r ∧
    u.reg 4 = Search.back (l.map loc.locate) ∧ u.reg 5 = Search.front (r.map loc.locate)
  count : u.size+3 = s.size+3*L.length

theorem run (a : Input d dir phi I loc side p L s h frame) :
    ∃ u, (directSpliceRoutine side).Runs s u (241*(1+L.length)) (s.size+3*L.length) ∧
      Cut d dir I loc side p L s u h frame := by
  obtain ⟨_,pkt⟩ := a.packet
  obtain ⟨u,_,run,_,post,table,_,cost⟩ :=
    DirectLinks.directSplice_located_runs a.rep (fun _ _ => rfl) a.edit a.heap a.sep
      a.stored a.root a.cursor pkt
  rcases post with ⟨same,_⟩ | ⟨_,_,out⟩
  · exact (a.changed same).elim
  refine ⟨u,run.mono cost le_rfl,out,table,out.anchors a.rep a.edit.exposed,?_⟩
  obtain ⟨_,g,_,_,_,_,_,_,_,_,_,heap,sep,count,_⟩ := out
  rw [Store.size,Store.size,heap,rows_union_card sep,a.heap,rows_union_card a.sep]
  omega

abbrev Width := 16+Wire.Width
def before : Fin Width := Fin.castAdd Wire.Width 10
def after : Fin Width := Fin.castAdd Wire.Width 12

def program (side : Bool) :=
  Forward.twice (directSpliceRoutine side) guardWindowBridgeRoutine 4 5 before after

theorem space {v : SpliceView} {u : MergerReplace.State} {b : Plan I side v L}
    (a : Input d dir phi I loc side v.old L s h frame)
    (cut : Cut d dir I loc side v.old L s u h frame) (eq : b.s.heap = u.heap)
    (sizes : b.output.first.w.size+b.output.second.w.size ≤ 432*(1+L.length)) :
    max (s.size+3*L.length) b.peak ≤ (MergerReplace.C+1802)*(M)+frame.keys.card := by
  have live := a.rep.live_space.trans (Nat.mul_le_mul_left MergerReplace.C
    (show 1+I.left.length+I.right.length ≤ (M) by omega))
  have size : s.size = h.keys.card + frame.keys.card := by rw [Store.size,a.heap,rows_union_card a.sep]
  have initial : b.s.size = u.size := congrArg (fun g : Rows 10 => g.keys.card) eq
  have := report_space (I:=I) (side:=side) (p:=v.old) (L:=L)
  have := cut.count
  rw [Nat.add_mul]
  unfold Plan.peak Billing.peak
  omega

end Prefix

end DCH.Unified.Merger.GuardWindowBridge
