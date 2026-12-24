module

public import DCH.Merger.Machine.ScanPivotDynamicQueryKeys
public import DCH.Merger.Machine.ScanPivotDynamicRanks
import Mathlib.Tactic

/-! Remember the physical partition at a suspended join. The ordinary descriptor invariant already covers an activated gap after the next exchange. A still-suspended gap additionally retains the original partition and the initial header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Ordinary Exchange ReversePatch ReverseWing Dynamic
variable {S T : Finset Point} {G : Finset Shortcut} {p q r : SiteEnd S T G}
  {heap : Storage} {xs : List ℕ} {table : CandidateTable S} {sites : HeldSites table p q}
  {rec_ tail : List (Exchange.Record table T G)}
  {book more : List Descriptor} {k u : ℕ}

def Strong (d : Descriptor) : SearchToken → Prop
  | .numeric .. => True
  | .gap ys splitter =>
    ∃(j : SplitterJoin.Closed ys) (z : Joined Ptr) (n a b : ℕ) (h : Header),
      splitter=.joined j ∧ d=.joined z (header z).1 (.new n a b h) ∧
      z.start=j.blocks.left.size ∧ z.stop=j.stop

def Stamp (s : SearchSlot) (d : Descriptor) := Strong d s.2.2.1

theorem mark_plain {ts : ReversePatch.Tape} (empty_ : Plain ts) (len : ts.length=book.length) :
    List.Forall₂ Stamp ts book := by
  induction ts generalizing book with
  | nil => cases book with | nil => exact .nil | cons => contradiction
  | cons t ts ih =>
    cases book with
    | nil => contradiction
    | cons d ds =>
      refine .cons ?_ (ih (fun x m => empty_ x (List.mem_cons_of_mem _ m)) (Nat.succ.inj len))
      have tag := empty_ t List.mem_cons_self
      unfold Stamp
      cases ht : t.2.2.1 <;> rw [ht] at tag <;> trivial

structure Certified (heap : Storage) (xs : List ℕ) (table : CandidateTable S)
    (rec_ : List (Exchange.Record table T G)) (book : List Descriptor) (k : ℕ) : Prop where
  stored : Anchored heap xs table rec_ book k
  tags : List.Forall₂ Stamp (rec_.map Key) book

theorem sized (records : Anchored heap xs table rec_ book k) : rec_.length=book.length := by
  induction records with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem certify (held : Anchored heap xs table rec_ book k) (plain_ : Plain (rec_.map Key)) :
    Certified heap xs table rec_ book k :=
  ⟨held,mark_plain plain_ (by rw [List.length_map,sized held])⟩

theorem Certified.detach (both : Certified heap xs table (rec_++tail) book k) :
    ∃a b i j,Certified heap xs table rec_ a i ∧ Certified heap xs table tail b j ∧
      book=a++b ∧ k=i+j := by
  obtain ⟨a,b,i,j,left,right,rfl,rfl⟩ := both.stored.separate
  have tags := both.tags
  rw [List.map_append] at tags
  obtain ⟨low,high⟩ := detach_slots tags (by rw [List.length_map,sized left])
  exact ⟨a,b,i,j,⟨left,low⟩,⟨right,high⟩,rfl,rfl⟩

theorem Certified.attach (l : Certified heap xs table rec_ book k)
    (h : Certified heap xs table tail more u) :
    Certified heap xs table (rec_++tail) (book++more) (k+u) :=
  ⟨l.stored.append h.stored,by rw [List.map_append];exact combine_slots l.tags h.tags⟩

abbrev Checked (heap : Storage) (xs : List ℕ) {p q : SiteEnd S T G}
    (sites : HeldSites table p q) (book : List Descriptor) (k : ℕ) :=
  Certified heap xs table (Exchange.stored sites) book k

theorem checked_cells (kept : KeptPayloads table bands sites)
    (ready : Book heap xs sites book k) : Checked heap xs sites book k :=
  certify ready (by rw [keys_of_cells];exact plain_cells kept)

theorem paste {other : HeldSites table q r}
    (l : Checked heap xs sites book k) (h : Checked heap xs other more u) :
    Checked heap xs (sites.append other) (book++more) (k+u) := by
  unfold Checked
  rw [stored_append]
  exact l.attach h

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
