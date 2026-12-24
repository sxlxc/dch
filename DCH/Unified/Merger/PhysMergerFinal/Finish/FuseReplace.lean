module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FusePath
import Mathlib.Tactic

/-! The complete compressed replacement on a supplied open lane span.
The predecessor and successor of the span are the two new tips. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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


theorem Frame.point (fr : Frame x h root d past gone cs g)
    (inc : past ⊆ x.lane d) (m : v ∈ x.lane d) : TaggedPointRow g v.cache v.point := by
  obtain ⟨_,lk,data⟩ := (Fuse.cache fr.state m).2
  exact ⟨_,(fr.cache inc m).trans lk,data⟩

theorem Frame.prepared (fr : Frame x h root d vs gone cs g)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) (first : vs.head? = some y)
    (last : vs.getLast? = some z) :
    Prepared g root d l r y z (cs.map Cut.addr).head? := by
  have sub : vs ⊆ x.lane d := by intro v m;simp [lane,m]
  have ml : l ∈ x.lane d := by simp [lane]
  have mr : r ∈ x.lane d := by simp [lane]
  have right : x.lane d = (pre++l::vs) ++ r::tail := by simp [lane]
  obtain ⟨_,lk,lc,one,_⟩ := line fr.state lane
  obtain ⟨_,rd,rc,_,two,_⟩ := line fr.state right
  have before_ : optPtr ((pre++l::vs).map Loc.addr).getLast? = .ptr z.addr := by
    rw [List.getLast?_map,List.getLast?_append]
    have same : (l::vs).getLast? = some z := by
      change ([l]++vs).getLast? = _
      rw [List.getLast?_append,last];rfl
    rw [same];rfl
  have after_ : front ((vs ++ r::tail).map Loc.addr) = .ptr y.addr := by
    obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq];rfl
  refine ⟨fr.deck.header,
    fun _ e => Finmap.mem_keys.mpr (fr.deck.forward.member (List.mem_of_head? e)),
    ⟨_,fr.read ml lk,?_,?_⟩,⟨_,fr.read mr rd,?_,?_⟩,
    fr.point sub ml,fr.point sub mr,fr.live (sub (List.mem_of_head? first)),
    fr.live (sub (List.mem_of_getLast? last))⟩
  · exact (compress_other (by decide)).trans lc
  · exact (compress_other (by decide)).trans (one.trans after_)
  · exact (compress_other (by decide)).trans rc
  exact (compress_other (by decide)).trans (two.trans before_)

structure Replaced (x : Data) (h : Heap) (root : ℕ) (d : Bool)
    (l r : Loc) (vs : List Loc) (t : Mem) (c : Cut) : Prop where
  endpoints : ∃ y z g gone keep, vs.head? = some y ∧ vs.getLast? = some z ∧
    Frame x h root d vs gone keep g ∧
    Output g t.heap root d l r [y,z] (keep.map Cut.addr).head? c
  cursor : t.reg 0 = .ptr l.addr
  stop : t.reg 1 = .ptr r.addr
  hdr : t.reg 2 = .ptr root
  ptr : t.reg 9 = .ptr c.addr

theorem replace_span (a : State x root h) (geo : Geometry x I)
    (links : Links h root d (x.cuts d)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) (nonempty : vs ≠ [])
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c, (replace d).Runs s t (39 * (visibleInside vs).length + 113) (s.size+3) ∧
      Replaced x h root d l r vs t c := by
  obtain ⟨g,gone,keep,path,fr⟩ := walk_of_frame (Frame.init a links mask) geo lane west east
    (List.nil_subset _) le_rfl
  have first := List.head?_eq_some_head nonempty
  have last := List.getLast?_eq_some_getLast nonempty
  obtain ⟨_,_,run,out,cut,left,right,hdr⟩ :=
    replace_runs path (fr.prepared lane first last) lo hi tag
  exact ⟨_,_,run.mono (by omega) le_rfl,⟨_,_,_,_,_,first,last,fr,out⟩,left,right,hdr,cut⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
