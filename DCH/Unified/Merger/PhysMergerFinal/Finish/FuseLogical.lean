module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMirror
import Mathlib.Tactic

/-! Exact logical heap accounting for the physical replacement. All
releases are real, and the three fresh records are shared by the two
descriptions without changing their contents. -/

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

variable {k : Heap} {t : Mem}

structure Model (x : Data) (h : Heap) (root : ℕ) (d : Bool)
    (l r : Loc) (vs : List Loc) (gone cs : List Cut) (k : Heap) (c : Cut) (f : Heap) : Prop where
  removed : Removed root d h (x.cuts d) gone cs k
  seen : ∀ u ∈ gone, ∀ v ∈ x.lane d, v.shortcut = some u.addr → v ∈ vs
  covered : ∀ v ∈ vs, ∀ i, v.shortcut = some i → i ∈ gone.map Cut.addr
  deck : Stable h k root d cs
  out : Output k f root d l r vs (cs.map Cut.addr).head? c

theorem from_frame (fr : Frame x h root d vs gone cs g)
    (out : Output g f root d l r [y,z] (cs.map Cut.addr).head? c)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z) :
    ∃ k m, Model x h root d l r vs gone cs k c m ∧ Compressed (result x d cs c vs) m f := by
  obtain ⟨k,del,eq⟩ := fr.model
  have sub : vs ⊆ x.lane d := by intro v hit;simp [lane,hit]
  have mask := fr.packed sub del eq
  have mirrored := placed_both (c:=c) fr.state mask lane west east first last fr.sub
  have live (i) (m : Deep (result x d cs c vs) i) : i ∈ g := by
    have shade := ((depth fr.state (j:=c.addr) (fun _ => rfl) lane west east first last).mp m).1
    have addr := shaded_live sub shade
    have orig : i ∈ h := fr.state.live i (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ addr)))))
    rw [mask.mem]
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp orig
    exact Finmap.mem_of_lookup_eq_some ((del.outside (shaded_off fr.state sub shade)).trans rd)
  obtain ⟨u,sp,blk⟩ := out.split
  have fixed : Compressed (result x d cs c vs) u u := by
    refine ⟨fun i => ?_⟩
    cases rd : u.lookup i with
    | none => rfl
    | some row =>
      have off : ¬Deep (result x d cs c vs) i := by
        intro hit
        refine sp.sep i ?_ (Finmap.mem_of_lookup_eq_some rd)
        rw [←Finmap.mem_keys,placed_keys,Finmap.mem_keys]
        exact live i hit
      rw [Option.map_some,compress_keep off]
  let m := placed k root d vs (cs.map Cut.addr).head? c.addr ∪ u
  have split : Split m (placed k root d vs (cs.map Cut.addr).head? c.addr) u := by
    exact ⟨rfl,fun i p => sp.sep i (mirrored.mem.mpr p)⟩
  refine ⟨k,m,⟨del,fr.seen,fr.covered,fr.deck.transfer (fun i mem => (eq i (sub_deck fr.sub mem)).symm),
    ⟨u,split,blk⟩⟩,?_⟩
  rw [sp.eq]
  exact mirrored.merge fixed

theorem Replaced.logical (e : Replaced x h root d l r vs t c)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) :
    ∃ gone cs k m, Model x h root d l r vs gone cs k c m ∧
      Compressed (result x d cs c vs) m t.heap := by
  obtain ⟨_,_,_,_,_,first,last,fr,out⟩ := e.endpoints
  exact ⟨_,_,from_frame fr out lane west east first last⟩

theorem logical_runs (a : State x root h) (geo : Geometry x I)
    (links : Links h root d (x.cuts d)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) (nonempty : vs ≠ [])
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t c gone cs k m, (replace d).Runs s t (39 * (visibleInside vs).length + 113) (s.size+3) ∧
      Model x h root d l r vs gone cs k c m ∧ Compressed (result x d cs c vs) m t.heap ∧
      t.reg 9 = .ptr c.addr ∧ t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  obtain ⟨_,_,run,e⟩ := replace_span a geo links mask lane west east nonempty lo hi tag
  obtain ⟨_,_,_,_,model,compressed⟩ := e.logical lane west east
  exact ⟨_,_,_,_,_,_,run,model,compressed,e.ptr,e.cursor,e.stop,e.hdr⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
