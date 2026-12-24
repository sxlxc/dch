module
public import DCH.Unified.Merger.DisjointCoreCreate.SpanSpace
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

open Overlay MergerInit SymbolicCreate Filter
open TieBookWrapper (volume)
namespace Archive

theorem slice_length (gs : List SymGap) (ms : List Marker) : (slice gs ms).length ≤ gs.length+ms.length := by
  have len (lo hi : SymX) (us : List Marker) : (split lo hi us).length = us.length+1 := by
    induction us generalizing lo with
    | nil => rfl
    | cons u us ih => simp [split,ih]
  induction gs generalizing ms with
  | nil => simp [slice]
  | cons g gs ih =>
    let p := takeBand g ms
    have size : p.taken.length+p.rest.length = ms.length := (DCH.MarkerGap.readWhile_cost ..).1
    have kept : (keepBand g p.taken).length ≤ p.taken.length := List.length_filter_le ..
    specialize ih p.rest
    rw [slice,List.length_append,len,List.length_cons]
    change (keepBand g p.taken).length+1+(slice gs p.rest).length ≤ _
    omega

theorem count (I : Inputs) (b : Bool) : (cells I b).length ≤ 16*volume I := by
  apply (slice_length _ _).trans
  have w := (windows_length _).trans (events_length I b)
  have n := (greedy_sub none (Ray.stream I b)).length_le.trans (MergerInit.Sweep.length_markers ..)
  have z := Bands.lengths I b
  change _ ≤ Bands.n I b at n
  unfold volume;omega

theorem certified_size {A B : List Point} {G : Finset Shortcut} {ss : List SiteData} {p : Params}
    (c : Certified p A B G ss) (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (sep : Disjoint A.toFinset B.toFinset) :
    slots ss ≤ A.length + 3*ss.length := by
  obtain ⟨_,parts,gs,eq,rfl,rows⟩ := c
  have ord : (parts.map Seeding.columns).Pairwise (fun p q => p.2 ≤ q.1) := by
    rw [eq,show A = UpperChain A.toFinset from legal.1,show B = UpperChain B.toFinset from legal.2]
    exact realBands_order gp sep
  have s := size_groups rows ord 0 (by simp) (Nat.zero_le _)
  have := List.toFinset_card_le A
  omega

variable {I : Inputs} {x : Data}

def ordinary (ss : List SiteData) := ss.filter fun s => s.owner.isNone

theorem Indexed.ordinary_size (a : Indexed x I) (leg : I.Legal) (b : Bool) :
    slots (ordinary (x.archive b)) ≤ 56*volume I := by
  obtain ⟨p,rows,cert,pad⟩ := (a.rows.and ((seed_archive (x:=x) leg b (a.cuts _)).and
    (TieBookWrapper.padded leg ∅))).exists
  have ok := cert (rows b)
  have len := (rows b).length_eq
  rw [List.length_map] at len
  have bound : (ordinary (x.archive b)).length ≤ 16*volume I := len.ge.trans (count I b)
  have n : (Inputs.side (painted p I ∅) b).length ≤ 8*volume I := by
    have l : (painted p I ∅).left.length = I.left.length+4 := pad.left
    have r : (painted p I ∅).right.length = I.right.length+4 := pad.right
    cases b <;> simp only [Inputs.side,↓reduceIte,Bool.false_eq_true,volume] <;> omega
  apply le_trans _ (show (Inputs.side (painted p I ∅) b).length +
      3*(ordinary (x.archive b)).length ≤ 56*volume I by omega)
  apply certified_size ok
  · cases b
    · exact pad.legal
    exact ⟨pad.legal.2,pad.legal.1⟩
  · cases b
    · exact pad.general
    rw [Finset.union_comm];exact pad.general
  cases b
  · exact pad.apart
  exact pad.apart.symm

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
