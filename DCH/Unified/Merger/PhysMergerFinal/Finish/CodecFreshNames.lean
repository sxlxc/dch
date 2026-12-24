module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDirectory
import Mathlib.Tactic

/-! The packet chain determines every base and its fresh locators carry no archive anchor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList DisjointCoreCreate.IndexLane
open InitLane TaggedBridgeSearch PointerBridgeSearch
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (leftRead)
open MergerReplace.Search (model atAddr)
variable {D : Directory} {b : Bool} {pkt : List Point} {ads : List ℕ} {p q : Word}

open TaggedLane
variable {E : Directory} {ids js : List ℕ}

def unpin (v : Loc) : Loc := {v with incident := none}

theorem unpin_assets (ok : Assets h vs) : Assets h (vs.map unpin) := by
  intro v m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨one,u,⟨loc,rec_⟩,avoid⟩ := ok z mz
  refine ⟨one,u,⟨loc,rec_⟩,?_⟩
  intro v m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact avoid z mz

theorem unpin_chart (ok : PacketChart h vs) : PacketChart h (vs.map unpin) := by
  obtain ⟨ys,nd,get⟩ := ok
  refine ⟨ys,nd,?_⟩
  intro v m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact get z mz

theorem packet_names (a : Packet10 D f p pkt ids) (b : Packet10 E f p pkt js) :
    ∀ q ∈ pkt, D.base q = E.base q := by
  induction pkt generalizing ids js p with
  | nil => simp
  | cons z zs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
    cases js with
    | nil => contradiction
    | cons j js =>
    obtain ⟨rfl,_,lk,ptr,tail⟩ := a
    obtain ⟨eq,_,rd,hit,next⟩ := b
    cases Word.ptr.inj eq
    cases Option.some.inj (lk.symm.trans rd)
    intro q mq
    rcases List.mem_cons.mp mq with rfl|m
    · exact Word.ptr.inj (ptr.symm.trans hit)
    exact ih tail next q m

theorem supplied_names {v : Loc} (a : Supplied D f p false pkt) (b : Supplied E f p false pkt)
    (m : v.point.pt ∈ pkt) (key : v.base = baseOf D v.point) : v.base = baseOf E v.point := by
  obtain ⟨_,left,_⟩ := a rfl
  obtain ⟨_,right,_⟩ := b rfl
  rw [key]
  unfold baseOf
  rw [packet_names left right _ m]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
