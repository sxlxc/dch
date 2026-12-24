module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekGuard
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekClear
import Mathlib.Tactic

/-! Read unsuppressed raw edge endpoints at an equality or an ordinary exit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

theorem ordinary (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (ml : l ∈ x.lane d) (mr : r ∈ x.lane d)
    (adj : Adjacent (upperVertices (A.side d).toFinset) (l.eval τ) (r.eval τ))
    (hit : pt.2 = edgeHeight (l.eval τ) (r.eval τ) pt.1)
    (live : pt ∈ upperClosure (A.side d).toFinset) (off : pt ∉ (A.side d).toFinset)
    (clear : ∀ w ∈ x.family τ d, pt.1 ∉ w.extent (upperClosure (A.side d).toFinset))
    (loaded : Load g east e.addr (if east then r else l) .nil) :
    Chosen x A τ d east g e pt.1 := by
  have m : (if east then r else l) ∈ x.lane d := by split <;> assumption
  exact ⟨some (if east then r else l),⟨_,packed_slot mask (by decide) (cache st m).1,
    .inl ⟨loaded,rfl⟩⟩,raw_answer east (fun _ => a.vert) ml mr adj
      (inside_edge adj hit live off) clear⟩

theorem equality (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (witness : EndRows x (!d) g e)
    (edge : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d))
    (held : e.matches τ high (.equality edge)) (east : Bool) :
    Chosen x A τ d east g e edge.point.1 := by
  obtain ⟨kind,_,line,ml,adj,seg⟩ := held
  have src := witness.ref.resolve_right (fun h => by rw [kind] at h; cases h.1)
  obtain ⟨left,right,_⟩ := src.2.2 _ ml
  rw [Bool.not_not] at left right
  have hit := Compare.on_line adj.2.2.1 seg
  have off : edge.point ∉ (A.side d).toFinset :=
    fun m => avoids a.gp a.dis edge.edge m (Compare.on_line edge.edge.2.2.1 edge.along)
  have live := (convex_upperClosure (A.side d).toFinset).segment_subset adj.1.1 adj.2.1.1 seg
  apply ordinary st mask a left right adj hit live off (a.clear adj hit edge.inner off)
  obtain ⟨_,rd,field⟩ := witness.bound
  obtain ⟨_,lk,data⟩ := witness.line _ ml
  change e.line = some line at ml
  refine .equality (j:=line.addr) ⟨_,rd,(field 0 (by decide)).trans ?_⟩
    ⟨_,rd,(field 2 (by decide)).trans ?_⟩
    ⟨_,lk,(data (pointField east) (by cases east <;> decide)).trans ?_⟩
  · change Word.scalar e.kind.code = _
    rw [kind]
    rfl
  · change optPtr (e.line.map Line.addr) = _
    rw [ml]
    rfl
  cases east <;> rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
