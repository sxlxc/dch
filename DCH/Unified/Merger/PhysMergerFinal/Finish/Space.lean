module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Bill
public import DCH.Unified.Merger.SpineBack.Space
import Mathlib.Tactic

/-! The caller only bounds the size at the entrance to the wire pass.
This includes all live windows and the caller's frame once. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open WireToBack
open BackChain (BackChainWidth)
open GuardWindowBridge.Schedule (Event)
open CrossingWire (WireStore Item)
open MergerCharges (report_space)

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window}

variable {es : List Event} {s : WireStore} {ps : List Item} {back : Fin BackChainWidth → Word}

def space (A : ℕ) := A + 85 + 12*C_back

theorem staged_size {lane : Fin 16 → Word}
    (left : BackChain.Preparation 6 false ⟨lane,s.heap⟩)
    (right : BackChain.Preparation 7 true ⟨lane,left.output.heap⟩)
    (lp : left.plan = p.left) (rp : right.plan = p.right)
    {west : BackPrep.FreshSites p.west} {east : BackPrep.FreshSites p.east}
    (links : BackPrep.siteLinkHeap west east right.output.heap = p.start.heap) :
    p.start.size ≤ s.size + p.left.w.size + p.right.w.size := by
  have l : left.output.size ≤ s.size + left.w.size := left.spec.1.output_size
  have r : right.output.size ≤ left.output.size + right.w.size := right.spec.1.output_size
  have stage : p.start.size = right.output.size := by
    change p.start.heap.keys.card = right.output.heap.keys.card
    rw [←links,BackPrep.siteLinkHeap_keys]
  rw [stage,←lp,←rp,left.spec.2.2.1,right.spec.2.2.1]
  omega

theorem peak_bound {sz A : ℕ}
    (edit : PerturbedEdit I K side q L J G flip)
    (stage : p.start.size ≤ s.size + p.left.w.size + p.right.w.size)
    (events : p.events = es) (count : es.length ≤ 2*L.length+12)
    (parts : p.left.space + p.right.space ≤ 6*C_back*(volume I+L.length))
    (entry : sz ≤ A*(volume I+L.length)+f.keys.card)
    (wire : s.size ≤ sz+5*es.length) :
    max (sz + 5*es.length + p.left.w.size + p.right.w.size)
      (p.size + (delivered I J q).length) ≤ space A * (volume I+L.length)+f.keys.card := by
  have payload : (delivered I J q).length ≤ volume I + L.length := by
    obtain ⟨_,eq⟩ := ordinaryEdit edit
    rw [←eq]
    exact (TieBookWrapper.delivered_size I _ q).trans
      ((Nat.add_le_add_left report_space _).trans (by unfold volume;omega))
  have pos : 1 ≤ volume I := by unfold volume;omega
  unfold space
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 12]
  rw [Nat.mul_assoc 6] at parts
  unfold Plan.size Slab.Plan.space at *
  rw [events]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish
