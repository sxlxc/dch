module

public import DCH.Merger.Machine.ScanPivotDynamicExtensionBase
import Mathlib.Tactic

/-! Preserve all old addresses of the retained tower. The inserted prefix or suffix is exactly the piece selected by the new crossing comparison. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
variable {T V : Finset Point} {v : SpliceView} {lo hi p q : Point}
  {old : CandidateTable V} {s : Slice (SiteInput V)}

variable {tab : CandidateTable T} {A : Type} {l r add : List A} {z : A} {x : ℝ}

private theorem portion {i k : ℕ} (ok : i+k≤tab.data.size) (ys : List A) :
    let a := tab.joinSlice i k
    (ys.drop a.first).take a.size=(ys.drop i).take k := by
  change (ys.drop (min i tab.data.size)).take (min (i+k) tab.data.size-min i tab.data.size)=_
  rw [Nat.min_eq_left ok,Nat.min_eq_left (by omega),Nat.add_sub_cancel_left]

theorem extend_left (base : s.past=l.length) (packet : add.length=v.fresh.length)
    (end_ : l.length+add.length+r.length=tab.data.size) (x : ℝ) :
    let full := v.extensionSlice false tab s.first s.past x
    let extra := v.fresh.countP (fun y => decide (y.1≤x))
    ((l++add++r).drop full.first).take full.size=
      ((l++z::r).drop s.first).take s.size++add.take extra := by
  let extra := v.fresh.countP (fun y => decide (y.1≤x))
  have cap : extra≤add.length := by rw [packet];exact List.countP_le_length
  have start := s.order.trans_eq base
  have len : (l.drop s.first).length=s.size := by rw [List.length_drop,Slice.size,base]
  have bounds : s.first+(s.size+extra)≤tab.data.size := by unfold Slice.size;omega
  change ((l++add++r).drop (tab.joinSlice s.first (s.size+extra)).first).take
    (tab.joinSlice s.first (s.size+extra)).size=_
  rw [portion bounds,List.append_assoc,List.drop_append_of_le_length start,
    List.drop_append_of_le_length start,←len,List.take_left,List.take_append,
    List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
    List.take_append,show extra-add.length=0 by omega,List.take_zero,List.append_nil]

theorem extend_right (base : s.first=l.length+1) (inside : s.size≤r.length)
    (packet : add.length=v.fresh.length)
    (end_ : l.length+add.length+r.length=tab.data.size) (x : ℝ) :
    let full := v.extensionSlice true tab s.first s.past x
    let extra := v.fresh.countP (fun y => decide (x≤y.1))
    ((l++add++r).drop full.first).take full.size=
      add.drop (add.length-extra)++((l++z::r).drop s.first).take s.size := by
  let extra := v.fresh.countP (fun y => decide (x≤y.1))
  have cap : extra≤add.length := by rw [packet];exact List.countP_le_length
  have ord := s.order
  let i := s.past+v.fresh.length-1-(s.size+extra)
  have start : i=l.length+(add.length-extra) := by unfold i Slice.size;omega
  have len : (add.drop (add.length-extra)).length=extra := by rw [List.length_drop];omega
  have bounds : i+(s.size+extra)≤tab.data.size := by omega
  change ((l++add++r).drop (tab.joinSlice i (s.size+extra)).first).take
    (tab.joinSlice i (s.size+extra)).size=add.drop (add.length-extra)++_
  rw [portion bounds,List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega : l.length≤ i),
    List.nil_append,start,Nat.add_sub_cancel_left,List.drop_append_of_le_length (by omega),
    List.take_append,List.take_of_length_le (by omega),len,Nat.add_sub_cancel,
    base,List.drop_append,List.drop_eq_nil_of_le (Nat.le_succ l.length),List.nil_append,Nat.add_sub_cancel_left]
  rfl

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
