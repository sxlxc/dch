module
public import DCH.Unified.Merger.DisjointCoreCreate.Alignment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Overlay SymbolicCreate MergerInit DCH.MarkerGap
namespace Archive

def split (lo hi : SymX) : List Marker → List SymGap
  | [] => [⟨lo,hi⟩]
  | m::ms => ⟨lo,m.origin⟩::split m.origin hi ms

def slice : List SymGap → List Marker → List SymGap
  | [],_ => []
  | g::gs,ms =>
    let p := takeBand g ms
    split g.lo g.hi (keepBand g p.taken) ++ slice gs p.rest

def cells (I : Inputs) (b : Bool) :=
  slice (windows (events I b)) (greedy none (Ray.stream I b))

def project (t : Params) (g : SymGap) := g.eval t

variable {U : Finset Point} {t : Params} {ms : List Marker} {vs : List Selected}

theorem split_eval (lo hi : SymX) (a : List.Forall₂ (Agrees U t) ms vs) :
    (split lo hi ms).map (project t) =
      intervals (lo.evalX t) (originColumns vs ++ [hi.evalX t]) := by
  induction a generalizing lo with
  | nil => rfl
  | @cons m v ms vs e _ ih =>
    rw [split,List.map_cons,ih]
    simp only [originColumns,List.map_cons,List.cons_append,intervals,project,SymGap.eval,e.atOrigin]

theorem slice_eval {gs : List SymGap} {bs : List ColumnBand} (V : List Selected)
    (cmp : Accurate U t) (rows : List.Forall₂ (Agrees U t) ms vs)
    (sorted : vs.Pairwise (fun p q => p.origin.1 < q.origin.1))
    (safe : ∀ g ∈ gs, SafeGap U t g)
    (match_ : List.Forall₂ (Span t) gs bs)
    (order : bs.Pairwise (fun p q => p.2 ≤ q.1))
    (live : ∀ b ∈ bs, vs.filter (inBand b) = V.filter (inBand b)) :
    (slice gs ms).map (project t) = bs.flatMap (spans (originColumns V)) := by
  induction match_ generalizing ms vs with
  | nil => rfl
  | @cons g b gs bs ok _ ih =>
    obtain ⟨_,rfl⟩ := ok
    obtain ⟨a,z⟩ := safe g List.mem_cons_self
    let test := fun v : Selected => decide (v.origin.1 < g.hi.evalX t)
    let p := readWhile test vs
    obtain ⟨x,y⟩ := takeBand_spec cmp rows (g:=g) z
    have hp : p.taken = vs.filter test ∧ p.rest = vs.filter (fun v => !test v) :=
      readWhile_spec test vs sorted (by simp [test];grind)
    have kept := keepBand_spec cmp x (g:=g) a
    have eq : p.taken.filter (fun v => decide (g.lo.evalX t < v.origin.1)) =
        V.filter (inBand (g.eval t)) := by
      rw [hp.1,List.filter_filter,← live _ List.mem_cons_self]
      apply List.filter_congr
      intro v _
      apply Bool.eq_iff_iff.mpr
      simp [test,inBand,SymGap.eval];grind
    have next (b : ColumnBand) (hb : b ∈ bs) :
        p.rest.filter (inBand b) = V.filter (inBand b) := by
      rw [hp.2,List.filter_filter,← live _ (.tail _ hb)]
      apply List.filter_congr
      intro v _
      have le : g.hi.evalX t ≤ b.1 := (List.pairwise_cons.mp order).1 _ hb
      simp [test,inBand];grind
    have s : p.rest.Pairwise (fun x y => x.origin.1 < y.origin.1) := hp.2 ▸ sorted.filter _
    have tail := ih y s (fun _ m => safe _ (.tail _ m)) (List.pairwise_cons.mp order).2 next
    rw [slice,List.map_append,List.flatMap_cons,tail,split_eval _ _ kept]
    change intervals _ (originColumns (p.taken.filter _) ++ _) ++ _ = _
    rw [eq,spans,originColumns,originColumns,List.filter_map];rfl

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
