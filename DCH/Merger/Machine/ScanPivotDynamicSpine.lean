module

public import DCH.Merger.Machine.ScanPivotDynamicChoice
import Mathlib.Tactic

/-! Relate the descriptor book to the actual reverse spine. Two distinct segments consume disjoint portions of the saved account. The relation describes the existing endpoint fingers and performs no search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

open Exchange
variable {table : CandidateTable S} {rs ts : List (Exchange.Record table T G)}
  {book : List Descriptor} {k u : ℕ}

variable {blocks : List (HeldSegment T G table)}
  {a b : HeldSegment T G table} {H : Finset Shortcut}

def flattened (bs : List (HeldSegment T G table)) :=
  bs.flatMap (fun b => Exchange.stored b.cells)

theorem rear_rows {bs : List (SiteBand T S H)} (s : Opposite (K:=G) table bs) :
    Exchange.outside s=flattened s.blocks := by
  induction s with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ _ _ ih => rw [outside,ih];rfl

def Portion (heap : Storage) (xs : List ℕ) (a : HeldSegment T G table)
    (book part : List Descriptor) (n : ℕ) :=
  Book heap xs a.cells part n ∧ part <:+: book

theorem Portion.push {head part : List Descriptor} (s : Portion heap xs a book part k) :
    Portion heap xs a (head++book) part k := by
  obtain ⟨b,f,g,rfl⟩ := s
  exact ⟨b,head++f,g,by simp [List.append_assoc]⟩

theorem segment (src : Anchored heap xs table (flattened blocks) book k) (mem : a∈blocks) :
    ∃part i,Portion heap xs a book part i ∧ i≤k := by
  obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
  rw [flattened,List.flatMap_append,List.flatMap_cons] at src
  obtain ⟨l,r,m,n,_,tail,rfl,rfl⟩ := src.separate
  obtain ⟨_,_,_,_,valid,_,rfl,rfl⟩ := tail.separate
  exact ⟨_,_,⟨valid,l,_,List.append_assoc ..⟩,by omega⟩

theorem pair (src : Anchored heap xs table (flattened blocks) book k)
    (l : a∈blocks) (r : b∈blocks) (ne : a≠b) :
    ∃p q i j,Portion heap xs a book p i ∧ Portion heap xs b book q j ∧ i+j≤k := by
  induction blocks generalizing k book with
  | nil => contradiction
  | cons c tail ih =>
    rw [flattened,List.flatMap_cons] at src
    obtain ⟨f,g,m,n,first,later,rfl,rfl⟩ := src.separate
    have hit : Portion heap xs c (f++g) f m := ⟨first,[],g,rfl⟩
    rcases List.mem_cons.mp l with rfl|inL
    · have inR := (List.mem_cons.mp r).resolve_left (Ne.symm ne)
      obtain ⟨q,j,right,paid⟩ := segment later inR
      exact ⟨_,_,_,_,hit,right.push,by omega⟩
    rcases List.mem_cons.mp r with rfl|inR
    · obtain ⟨p,i,left,paid⟩ := segment later inL
      exact ⟨_,_,_,_,left.push,hit,by omega⟩
    obtain ⟨p,q,i,j,left,right,paid⟩ := ih later inL inR
    exact ⟨_,_,_,_,left.push,right.push,by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
