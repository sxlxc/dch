module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSubset
import Mathlib.Tactic

/-! The edited span lies strictly inside the cut and leaves both guard transitions of every cut untouched. -/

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

open SpineCore.Init

theorem cut_in {cs : List Cut} (hd : c ∈ cs) (eq : cs = x.cuts d)
    (m : i ∈ c.ids) : i ∈ cutKeys x := by
  subst cs
  refine List.mem_flatMap.mpr ⟨c,?_,m⟩
  cases d
  · exact List.mem_append_left _ hd
  exact List.mem_append_right _ hd

include w
theorem Repaired.guard_adjacent (pair : Consecutive (x.lane d) l r)
    (ne : l.shortcut ≠ r.shortcut) : Consecutive (y.lane d) l r := by
  obtain ⟨pre,tail,before,after⟩ := w.prepared.model.span
  by_cases side : d = b
  · rw [side,before] at pair
    rw [side,after]
    rcases splice_pair vs pair with pair|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair
    · exact (ne w.prepared.inside.buried.left).elim
    exact (ne w.prepared.inside.buried.right.symm).elim
  have opp : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rwa [opp,w.prepared.model.other,←opp]

theorem Repaired.rebracket (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (mc : c ∈ (Codec.candidate x y ll rr stream).cuts d)
    (guard : DisjointCore.Bracket (x.lane d) c l r) :
    DisjointCore.Bracket (y.lane d) c l r := by
  obtain ⟨_,ord,run⟩ := guard.run.exists
  obtain ⟨_,left,ent⟩ := Ends.enter_of ord guard.left guard.neLeft run guard.nonempty
  obtain ⟨_,right,ext⟩ := Ends.leave_of ord guard.right guard.neRight run guard.nonempty
  exact Ends.stored_bracket (x:=Codec.candidate x y ll rr stream) logic.bare (w.guard_adjacent left ent.1) ent
    (w.guard_adjacent right ext.1) ext mc

include pro stk
theorem Repaired.endpoints (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (ov : SpineOverlay x outer h) :
    CutEndpoints (Codec.candidate x y ll rr stream) (finalHeap win D I J G u' p q) := by
  intro d c mc
  obtain ⟨_,_,live,_⟩ := stk.valid
  have old : c ∈ x.cuts d := by rw [←w.cuts]; exact mc
  obtain ⟨l,r,br,lk⟩ := ov.endpoints _ _ old
  have pos := cut_in old rfl (List.mem_cons_self (a:=c.addr))
  rw [w.region_off pro stk (List.mem_append_left _ pos)
    (cut_not_owner live.graph.unique pos)]
  exact ⟨_,_,w.rebracket logic mc br,lk⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
