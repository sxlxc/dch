module

public import DCH.Unified.Merger.PosState.View
public import DCH.Unified.Merger.SiteWorklistFast.Site
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open SiteWorklistFast (FastSite fastReserve Owns)
open SplitterFast (fastSplitter)
open FingerTree24Mut (Item)

def treeRate := SplitterFast.scale * 4 + SplitterFast.C_open

private theorem weight_bound (f : ℕ → ℕ) (xs : List ℕ) :
    (xs.map fun i => FingerTree.degreeCredit (f i)).sum ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    unfold FingerTree.degreeCredit at *
    split_ifs <;> omega

theorem tree_bound {w : Word} {xs : List Item} {p : ℕ} {h : Rows 10}
    (shape : Splitter.OpenShape w xs p h) : p ≤ 4 * xs.length := by
  cases shape with
  | empty => simp
  | live m =>
    obtain ⟨_,t,_,rfl,nd,_,_,_,_,_,rfl⟩ := m
    have le := t.allAddrs_length_le
    unfold FingerTree24Mut.NTree.allAddrs at nd le
    rw [List.length_append] at le
    rw [← t.potential_eq_credit (List.nodup_append.mp nd).2.1]
    exact (weight_bound ..).trans (by omega)

def openSite (b : Bool) (w : Word) (xs : List Item) (p : ℕ) : FastSite :=
  ⟨⟨.nil,.nil,.nil,.nil,.nil,b,false,w,Splitter.firstPtr xs,Splitter.lastPtr xs⟩,
    Splitter.values xs,fastSplitter.openPhi (Splitter.values xs) p,false,false⟩

theorem open_owns {w : Word} {xs : List Item} {p : ℕ} {h : Rows 10}
    (shape : Splitter.OpenShape w xs p h) (b : Bool) :
    Owns (openSite b w xs p) h ∧ (openSite b w xs p).phi ≤ treeRate * (1+xs.length) := by
  constructor
  · change ∃ q, FingerTree24SplitJoin.Rep w (Splitter.firstPtr xs) (Splitter.lastPtr xs)
      (Splitter.values xs) q h ∧ _ = fastSplitter.openPhi _ q
    refine ⟨p,?_,rfl⟩
    simpa [FingerTree24SplitJoin.endWord,Splitter.firstPtr,Splitter.lastPtr,
      Splitter.values,FingerTree24SplitJoin.entries] using (SplitterIO.model shape).toRep
  have bound := Nat.mul_le_mul_left SplitterFast.scale
    ((tree_bound shape).trans (show 4 * xs.length ≤ 4 * (1+xs.length) by omega))
  rw [← Nat.mul_assoc] at bound
  apply (SplitterFast.openPhi_le_linear (Splitter.values xs) p).trans
  rw [treeRate,Nat.add_mul,Splitter.values,List.length_map]
  exact Nat.add_le_add bound le_rfl

def Archive (raw : Rows 10) (I : Inputs) (b : Bool) (xs : List Site) (x : FastSite) :=
  ∃ w items p tree, Seed.Contains tree raw ∧ (Owns x tree ∧ Splitter.OpenShape w items p tree) ∧
    Seed.Payloads raw b (I.side b) items ∧ items.map Item.addr = xs.map Site.leaf ∧
    x = openSite b w items p ∧ x.phi ≤ treeRate * (1+xs.length)

theorem archive_of_lane {raw : Rows 10} {I : Inputs} {b : Bool} {xs : List Site}
    (l : Lane raw I b xs) : ∃ x, Archive raw I b xs x := by
  obtain ⟨w,is,p,tree,inc,sh,data,eq⟩ := l.splitter
  obtain ⟨own,bound⟩ := open_owns sh b
  have size : is.length = xs.length := by simpa using congrArg List.length eq
  exact ⟨_,w,is,p,tree,inc,⟨own,sh⟩,data,eq,rfl,by rw [← size];exact bound⟩

end DCH.Unified.Merger.PosState
