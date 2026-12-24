module

public import DCH.Merger.Machine.ScanPivotDynamicInstant
import Mathlib.Tactic

/-! Success of the logged special split follows the actual rank chosen by the pointer fingers, discharging the success premise of both ordinary recursions. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {full : Slice (SiteInput S)}
  {p q : PointCertificate S T G} {fallback : SiteInput S}
  {ys : List ℝ} {j : SplitterJoin.Closed ys} {z : Joined Ptr}
  {a : JoinQuery j p q (chainRecord S fallback)} {l r : TreeSplitter.Open ℝ} {x : ℝ} {i : ℕ}

theorem immediate_stage (win : Window heap loc full xs)
    (keys : ys=full.items.map (fun u => u.p.1))
    (seq : z.rows=xs.map Ptr.cell) (low : z.start=j.blocks.left.size) (high : z.stop=j.stop)
    (said : a.answer=.split l x r) (rank : l.ends.size=i+1) :
    ∃out k,Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input z.start z.stop (.cut out) k ∧
      out.Valid (xs.map Ptr.cell) (i+1) ∧ k+out.bank≤z.saved+55 := by
  have size : full.size=ys.length := by rw [keys,List.length_map,Slice.length_items]
  have eq : xs.length=ys.length := win.length.trans size
  have ok := win.mapping
  have uniq := unique (s:=.fresh full) win
  change Dynamic.Unique (row xs) full.size at uniq
  rw [size] at ok uniq
  have ord : Fits (row xs) 0 ys.length z.rows := by
    rw [seq]
    refine ⟨by simp [eq],?_⟩
    intro i h
    rw [List.length_map] at h
    rw [List.getElem_map,Nat.zero_add,row_real h]
  have bits := immediate_marks win keys a
  obtain ⟨out,k,run,corr,bill⟩ := special ok uniq ord low high bits a.shrink
  have input := (Header.correct (heap:=heap) (header_ok seq)
    (by rw [low,eq];exact j.valid.bracket.ordered.trans j.valid.bracket.bounded)).1
  rw [low,high,eq] at input
  cases out with
  | pause y =>
    obtain ⟨next,same,_⟩ := corr
    have data_ := (j.split a.colors a.shrink).property.1
    change (joinedAnswer a.sorted a.colors (j.split a.colors a.shrink).val.reply data_).val=_
      at said
    generalize (j.split a.colors a.shrink).val.reply=ans at data_ said same
    subst ans
    contradiction
  | cut v =>
    obtain ⟨m,obs,hit⟩ := corr
    have index_ := (split_rank said obs).symm.trans rank
    rw [index_,seq] at hit
    rw [input,low,high]
    exact ⟨_,_,run,hit,bill⟩

theorem child_windows (win : Window heap loc full xs) (lt : i<full.size) :
    Window heap loc (full.left (i+1) lt) (xs.take (i+1)) ∧
    Window heap loc (full.right (i+1) lt) (xs.drop i) := by
  exact ⟨⟨(win.segment.parts _).1,
      by rw [List.map_take,win.labels,Slice.left_items,List.map_take],
      by rw [List.map_take,win.names,Slice.left_items,List.map_take]⟩,
    ⟨(win.segment.parts _).2,
      by rw [List.map_drop,win.labels,Slice.right_items,Nat.add_sub_cancel,List.map_drop],
      by rw [List.map_drop,win.names,Slice.right_items,Nat.add_sub_cancel,List.map_drop]⟩⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
