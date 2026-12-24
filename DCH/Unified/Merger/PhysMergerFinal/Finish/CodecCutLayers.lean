module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecClip
import Mathlib.Tactic

/-! Cut caches, neighboring links and symbolic shortcut chains in the reconstructed body. -/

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

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

def CutLayers (h : Heap) (cs : List Cut) := ∀ i (hi : i < cs.length),
  let c := cs[i]
  h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
  h.lookup c.right.cache = some (cutPointRow c.right.point) ∧
  h.lookup c.addr = some (cutRow c (prev (cs.map Cut.addr) i) (next (cs.map Cut.addr) i))

theorem cut_chain {cs : List Cut} (all : CutLayers h cs) :
    SymbolicCreate.SymShortcutList h (DisjointCore.front (cs.map Cut.addr))
      (cs.map Cut.symbolic) (cs.map Cut.addr) := by
  refine ⟨by cases cs <;> rfl,?_⟩
  have rows : ∀ i (hi : i < cs.length), let c := cs[i]
      h.lookup c.left.cache = some (cutPointRow c.left.point) ∧
      h.lookup c.right.cache = some (cutPointRow c.right.point) ∧
      ∃ w, h.lookup c.addr = some (cutRow c w (DisjointCore.next (cs.map Cut.addr) i)) := by
    intro i hi
    exact ⟨(all i hi).1,(all i hi).2.1,_,(all i hi).2.2⟩
  clear all
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨l,r,p,hd⟩ := rows 0 (by simp)
    refine ⟨⟨_,_,_,hd,rfl,rfl,?_,Cut.tagged l,Cut.tagged r⟩,ih ?_⟩
    · cases cs <;> rfl
    intro i hi
    exact rows (i+1) (by simpa)

include w pro stk
theorem Repaired.cut_layers (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h) (d : Bool) :
    CutLayers (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)) (y.cuts d) := by
  rw [w.cuts]
  intro i hi
  have mem := List.getElem_mem hi
  have read {j} {row : Row} (m : j ∈ ((x.cuts d)[i]).ids) (rd : base.lookup j = some row) :=
    w.old_region pro stk live ov (List.mem_append_left _ (cut_in mem rfl m))
      (cut_not_owner live.graph.unique (cut_in mem rfl m)) rd
  obtain ⟨l,r,lk⟩ := (live.graph.lanes d).cut i hi
  exact ⟨read (by simp [Cut.ids]) l,read (by simp [Cut.ids]) r,
    read (by simp [Cut.ids]) lk⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
