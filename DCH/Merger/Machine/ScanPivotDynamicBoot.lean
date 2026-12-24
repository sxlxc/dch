module

public import DCH.Merger.Machine.ScanPivotDynamicStart
import Mathlib.Tactic

/-! Creation supplies both sources independently. The cursors that locate the start and stop of each interval never move left. Each collected interval is paid from the archive volume, including the repeated endpoint when consecutive intervals overlap. -/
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

open EqualityIndex.Pivot.Shared.Incremental
variable {table : CandidateTable S} {i j : ℕ} {col : ℝ} {incl : Bool}

open Exchange
inductive Sweep (heap : Storage) (loc : Point → ℕ) (t : Tape Ptr) (table : CandidateTable S) :
    {p q : SiteEnd S T G} → Sites table p q → Ptr → Ptr → List Descriptor → ℕ → ℕ → Prop
  | done {x y} (p : SiteEnd S T G) : Sweep heap loc t table (.done p) x y [] 1 0
  | skip {e f width sign x y k n book} {z : SiteEnd S T G} {tail : Sites table (.equality f) z}
      (rest : Sweep heap loc t table tail x y book k n) :
      Sweep heap loc t table (.step (.reverse e f width sign) tail) x y book (k+1) n
  | store {p q r : SiteEnd S T G} {arc : Archived table p q}
      {sound width u v x y c d k n m h xs rec_ book} {tail : Sites table q r}
      (low : Seek heap t false p.point.1 u x c)
      (high : Seek heap t true q.point.1 v y d)
      (gather : Collect t y x (xs.map Ptr.cell))
      (build : Start heap loc xs arc rec_ k n)
      (rest : Sweep heap loc t table tail x y book m h) :
      Sweep heap loc t table (.step (.forward p q arc sound width) tail) u v (rec_::book)
        (c+d+setupFee xs+k+4+m) (n+h)

variable {sites : Sites table p q} {n : ℕ}

private theorem rows_eq (a : Archived table p q) : ArchiveSpace.storedRows a.cell=a.saved.rows.size := by
  cases p <;> cases q <;> rfl

theorem sweep (mem : Memory heap loc table xs) (init : SeedQueue table (inside sites) n)
    (u : Passed table false p.point.1 i) (v : Passed table true p.point.1 j) :
    ∃book work after,Sweep heap loc (source heap xs) table sites (row xs (i+1)) (row xs (j+1))
      book work after ∧ Installed heap loc table (inside sites) book after ∧
      work+after+i+j≤2*table.data.size+20000*n+14*sites.records.length+
        7*ArchiveSpace.forwardRows sites+1 := by
  induction sites generalizing i j n with
  | done p =>
    have := u.1
    have := v.1
    exact ⟨_,_,_,.done p,.nil,by omega⟩
  | step c tail ih =>
    have width := c.width
    rw [Sites.records,List.length_cons,ArchiveSpace.forwardRows]
    cases c with
    | reverse =>
      obtain ⟨_,_,_,rest,book,fee⟩ := ih init (u.raise width.le) (v.raise width.le)
      exact ⟨_,_,_,.skip rest,book,by omega⟩
    | forward p q arc sound lt =>
      cases init with
      | cons first more =>
        obtain ⟨low,high⟩ := limits arc.frame arc.valid.1 lt.le
        obtain ⟨_,l,iCost⟩ := seek mem u low
        obtain ⟨_,h,jCost⟩ := seek mem (v.raise lt.le) high
        have win : Window heap loc arc.saved.rows (segmentOf xs arc.saved.rows) :=
          mem.slice arc.frame.backing
        have gather := collect mem arc.saved.rows.order (by rw [count mem];exact high.1.1)
        obtain ⟨_,_,_,seed,head_,spent_⟩ := startup first win
        obtain ⟨_,_,_,rest,book,fee⟩ := ih more (low.1.raise lt.le) high.1
        refine ⟨_,_,_,.store l h gather seed rest,.cons win head_ book,?_⟩
        rw [ArchiveSpace.rows,rows_eq arc]
        change setupFee (List.take (arc.saved.rows.past-arc.saved.rows.first) (List.drop arc.saved.rows.first xs))+_+_≤_ at spent_
        omega

theorem provision (mem : Memory heap loc table xs) (init : SeedQueue table (inside sites) n) :
    ∃book work after,Sweep heap loc (source heap xs) table sites (row xs 1) (row xs 1)
      book work after ∧ Installed heap loc table (inside sites) book after ∧
      work+after≤2*table.data.size+20000*n+14*sites.records.length+
        7*ArchiveSpace.forwardRows sites+1 := by
  exact sweep mem init (i:=0) (j:=0) ⟨Nat.zero_le _,by intros;omega⟩ ⟨Nat.zero_le _,by intros;omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
