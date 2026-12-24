module

public import DCH.Merger.Machine.ScanPivotDynamicHeader
import Mathlib.Tactic

/-! The special query that created a suspended GapState uses the live heap and the two wing trees directly. On exchange the saved descriptor can fund its new header and bracket out of the remaining packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S}
  {p q : PointCertificate S T G} {read : ℝ → SiteInput S} {s : GapState read p q}
  {sep : p.right.1<q.left.1} {full : Slice (SiteInput S)} {rows : SliceRows p.origin q.origin full}
  {frame : CandidateFrame tab p.origin q.origin full} {keys : s.keys=full.items.map (fun u => u.p.1)}
  {j : SplitterJoin.Closed s.keys} {z : Joined Ptr}
local notation "cell_" => HeldCell.joined p q read s sep full rows frame keys
local notation "st_" => Archived.saved (HeldCell.active cell_)

private theorem projection {a : JoinQuery j p q read} (said : a.answer=.pause s.splitter) :
    ∃later : SplitterJoin.Closed s.keys,(j.split a.colors a.shrink).val.reply=.suspended later ∧
    s.splitter=.joined later ∧ s.splitter.colors=a.colors := by
  have data_ := (j.split a.colors a.shrink).property.1
  change (joinedAnswer a.sorted a.colors (j.split a.colors a.shrink).val.reply data_).val=_
    at said
  generalize (j.split a.colors a.shrink).val.reply=ans at data_ said ⊢
  cases ans with
  | suspended later =>
    change TreeSplitter.Answer.pause (.joined later)=.pause s.splitter at said
    have id_ := TreeSplitter.Answer.pause.inj said
    exact ⟨later,rfl,id_.symm,by rw [←id_];exact data_.1⟩
  | split => contradiction

include sep rows frame keys
private theorem old_marks (win : Window heap loc full xs) :
    Marks s.keys.length (row xs) (evaluate heap (some p.right) (some q.left)) s.splitter.colors := by
  let active_ := s.activate sep full rows frame keys
  have previous := win.marks active_.valid.2.2.1
  have eq := s.same_size keys
  have point := (searchCast_spec eq s.splitter.colors (cursorOf s.splitter)).1
  intro i le
  rw [←point]
  exact previous i (by omega)

theorem suspended_stage (win : Window heap loc full xs) (seq : z.rows=xs.map Ptr.cell)
    (l : z.start=j.blocks.left.size) (r : z.stop=j.stop)
    (a : JoinQuery j p q read) (said : a.answer=.pause s.splitter) :
    ∃(later : SplitterJoin.Closed s.keys),∃y k,s.splitter=.joined later ∧
      Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input j.blocks.left.size j.stop (.pause y) k ∧
      y.rows=xs.map Ptr.cell ∧ y.start=later.blocks.left.size ∧ y.stop=later.stop ∧
      k+y.saved≤z.saved+55 := by
  obtain ⟨later,obs,save,colors⟩ := projection said
  have eq : xs.length=s.keys.length := win.length.trans (s.same_size keys)
  have ok := win.mapping
  have uniq := unique (s:=.fresh full) win
  change Dynamic.Unique (row xs) full.size at uniq
  rw [s.same_size keys] at ok uniq
  have marks := old_marks (s:=s) (rows:=rows) (frame:=frame) (keys:=keys) (sep:=sep) win
  rw [colors] at marks
  have ord : Fits (row xs) 0 s.keys.length z.rows := by
    rw [seq]
    refine ⟨by simp [eq],?_⟩
    intro i h
    rw [List.length_map] at h
    rw [List.getElem_map,Nat.zero_add,row_real h]
  obtain ⟨out,k,run,corr,bill⟩ := special ok uniq ord l r marks a.shrink
  have input := (Header.correct (heap:=heap) (header_ok seq)
    (by rw [l,eq];exact j.valid.bracket.ordered.trans j.valid.bracket.bounded)).1
  rw [l,r,eq] at input
  rw [obs] at corr
  cases out with
  | pause y =>
    obtain ⟨next,same,items_,left,right⟩ := corr
    obtain rfl := SplitterJoin.Reply.suspended.inj same
    rw [input]
    exact ⟨_,_,_,save,run,items_.trans seq,left,right,bill⟩
  | cut v =>
    obtain ⟨i,no,_⟩ := corr
    exact False.elim no

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
