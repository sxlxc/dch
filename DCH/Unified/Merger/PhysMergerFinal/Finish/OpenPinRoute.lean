module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinLinks
import Mathlib.Tactic



@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}


open DisjointCoreFront
variable {tab : IncidentTable} {d : Bool} {w : SpineBack.Window} {r : ℕ}
  {pre tail : List Loc} {l : Loc}

theorem clear (read : PinUndo.Links x d g)
    (at_ : x.lane d = pre ++ v::tail) (outside : ¬SpineFront.Sheltered (x.lane d) v) :
    ¬scalarTag g v.addr := by
  obtain ⟨_,rd,tag⟩ := (read.loc _ _ _ at_).2.2.resolve_right (fun e => outside e.2)
  rintro ⟨_,same,val⟩
  cases Option.some.inj (rd.symm.trans same)
  rw [tag] at val
  revert val
  cases v.shortcut <;> simp [optPtr]

def Linked (x : Data) (h : Heap) (d : Bool) :=
  (∀ v ∈ x.lane d, v.cache ∈ x.all.map Loc.cache ∧ v.cache ∈ h) ∧
  ∀ {g u f}, PinsOnly x h g → Split u g f → PinUndo.Links x d u

theorem linked (raw : Raw x r tab h) (parts : Pieces x (GraphRows.body x (canonical x h)))
    (c : Circuit x h w) (ord : Interval x w) (mask : Repair.SafeMask x w h)
    (p : PinsOnly x h g) (d : Bool) : Linked x g d := by
  refine ⟨?_,fun new_ sp => (links raw parts c ord mask (more p new_) d).extend
    (fun _ _ rd => sp.read rd)⟩
  intro v mv
  refine ⟨List.mem_map_of_mem (inAll mv),?_⟩
  obtain ⟨_,lk,_⟩ := raw.cache v (inAll mv)
  obtain ⟨_,rd,_⟩ := p.retain lk
  exact Finmap.mem_of_lookup_eq_some rd

theorem Linked.west (has : Linked x h d) (at_ : x.lane d = pre ++ l::v::tail)
    (outside : ¬SpineFront.Sheltered (x.lane d) l) :
    Route x h false (v::((pre++[l]).filter (visible x)).reverse) := by
  have eq : x.lane d = (pre++[l]) ++ v::tail := by simpa using at_
  constructor
  · intro u m
    simp only [List.mem_cons,List.mem_reverse,List.mem_filter] at m
    apply has.1
    rw [eq]
    exact m.elim (fun e => by simp [e]) (fun e => List.mem_append_left _ e.1)
  intro g u f p sp
  have read := has.2 p sp
  refine (read.prefixRev eq).cons (read.loc _ _ _ eq).2.1 (read.west eq (.inr ?_))
  intro y mem
  simp at mem
  subst y
  exact clear read at_ outside

theorem Linked.eastward (has : Linked x h d) (at_ : x.lane d = pre ++ v::tail)
    (outside : ¬SpineFront.Sheltered (x.lane d) v) :
    Route x h true (v::tail.filter (visible x)) := by
  constructor
  · intro u m
    simp only [List.mem_cons,List.mem_filter] at m
    apply has.1
    rw [at_]
    exact List.mem_append_right _ (List.mem_cons.mpr <| m.imp_right And.left)
  intro g u f p sp
  have read := has.2 p sp
  exact read.start at_ (clear read at_ outside)

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
