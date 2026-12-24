module

public import DCH.Merger.Machine.SoloRemoved
import Mathlib.Tactic

/-! Actual public packet and report for a replacement discarding its
coordinate on the sole nonempty input. Both input-base ownership and
the restored source thread are available after the caller erases the
output spine. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloRemoved
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

set_option maxHeartbeats 3000000 in
theorem public_call (d : Bool) (s : (program d).machine.State) (root : ℕ)
    (I : Inputs) (legal : I.Legal) (other : I.side (!d)=[])
    (pre post : List Cell) (old : Cell) (source : Thread s.heap root (pre++old::post))
    (values : I.side d=(pre++old::post).map Cell.point) (hdr : s.reg 9=.ptr root)
    (L : List Point) (edit : LegalReplace I d old.point L) (discard : old.point∉L)
    (reuse : Point → Option ℕ)
    (allowed : ∀ q∈L, ∀ i, reuse q=some i → ∃ row, s.heap.lookup i=some row ∧ row 0=.scalar q.1 ∧ row 1=.scalar q.2) :
    let P := program d
    let pk := P.marshalUsing s reuse L
    let st := P.start pk.state (if d then P.replaceRight else P.replaceLeft) (.ptr old.addr) pk.head
    ∃ (xs : List Cell) (r : CallResult P.machine.State),
      xs.map (fun q => (q.point,q.base))=pk.bases ∧ xs.map Cell.point=I.report (I.replace d old.point L) ∧
      (pre++xs++post).map Cell.point=(I.replace d old.point L).side d ∧
      P.evaluates st r ∧ r.output=xs.map Cell.addr ∧
      Thread r.state.heap root (pre++xs++post) ∧ r.state.reg 9=.ptr root ∧
      r.time≤14*L.length+30 ∧ r.peak≤s.heap.keys.card+3*L.length ∧
      r.state.heap.keys.card+2≤s.heap.keys.card+2*L.length := by
  dsimp only
  let P := program d
  let pk := P.marshalUsing s reuse L
  let st := P.start pk.state (start d) (.ptr old.addr) pk.head
  have label : (if d then P.replaceRight else P.replaceLeft)=start d := by cases d <;> rfl
  rw [label]
  obtain ⟨xs,data⟩ := decode_packet (code:=text_ d) (entry:=start d) s reuse L allowed
  change Decoded s pk L xs at data
  let m : Memory := ⟨st.reg,st.heap⟩
  have chain : Thread m.heap root (pre++old::post) := source.extend data.old
  have apart : (xs.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr) := by
    intro i fresh prior
    apply data.fresh i fresh
    rcases List.mem_cons.mp prior with eq|mem
    · obtain ⟨row,lk,_⟩ := fetch source.forward.1
      exact eq ▸ Finmap.mem_of_lookup_eq_some lk
    · exact source.cells.live _ mem
  have original : I.side d=pre.map Cell.point++old.point::post.map Cell.point := by simpa using values
  obtain ⟨newSide,report,_⟩ := Solo.edit_geometry legal edit other original discard
  have inc := (BaseChain.of_canonical (legal.side_canonical d)).increasing
  rw [original] at inc
  have before : old.point∉pre.map Cell.point := fun h => ((List.pairwise_append.mp inc).2.2 _ h _ List.mem_cons_self).false
  have after_ : old.point∉post.map Cell.point := fun h => ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ h).false
  have gone : old.point∉(pre++xs++post).map Cell.point := by simp [before,data.values,discard,after_]
  have p : m.regs 0=.ptr old.addr := by simp [m,st,Program.start,show P.port 0=(0 : Fin 10) from rfl,show P.port 1=(1 : Fin 10) from rfl,Function.update]
  have x : m.regs 1=head xs := by simpa [m,st,Program.start,show P.port 1=(1 : Fin 10) from rfl] using data.head_eq.symm
  have h : m.regs 9=.ptr root := by
    simp [m,st,Program.start,show P.port 0=(0 : Fin 10) from rfl,show P.port 1=(1 : Fin 10) from rfl,Function.update,data.registers,hdr]
  obtain ⟨r,eval_,out_,rest,root_,time,peak,size⟩ := run d m root pre post xs old chain data.chain apart gone p x h
  have len : xs.length=L.length := by simpa using congrArg List.length data.values
  have count : m.heap.keys.card≤s.heap.keys.card+2*L.length := data.size
  exact ⟨xs,r,data.bases,data.values.trans report.symm,by simp [data.values,newSide],eval_,out_,rest,root_,
    by omega,by omega,by omega⟩

end DCH.Merger.Physical.SoloRemoved
