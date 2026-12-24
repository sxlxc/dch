module

public import DCH.Merger.Machine.SplicePayload
public import DCH.Merger.SpliceLocality
import Mathlib.Tactic

/-! Invoke the linked source replacement prefix on the public packet.
The theorem restores the representation of the complete edited source
and its caller bases, ready for the following certificate repair. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code FingerTree.Code.Flow

theorem Extends.read {h k : Storage} (ex : Extends h k) {a j w} (read_ : FingerTree.Code.read h a j=some w) :
    FingerTree.Code.read k a j=some w := by
  obtain ⟨v,lk,eq⟩ := fetch read_
  simp [FingerTree.Code.read,ex _ _ lk,eq]

theorem Extends.links {h k : Storage} (ex : Extends h k) {f xs w} (old : Links h f xs w) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨Extends.read ex old.1,ih old.2⟩

theorem Thread.extend {h k : Storage} {root xs} (s : Thread h root xs) (ex : Extends h k) : Thread k root xs :=
  ⟨Extends.links ex s.forward,Extends.links ex s.backward,s.unique,ex.chain s.cells⟩

theorem Thread.neighbors {h : Storage} {root : ℕ} {pre post : List Cell} {old : Cell} (s : Thread h root (pre++old::post)) :
    FingerTree.Code.read h old.addr 8=some (ptr (lastAddr pre)) ∧
    FingerTree.Code.read h old.addr 1=some (ptr (headAddr post)) := by
  have f : Links h 1 ((root::pre.map Cell.addr)++old.addr::post.map Cell.addr) .nil := by simpa using s.forward
  have r : Links h 8 ((root::(post.map Cell.addr).reverse)++old.addr::(pre.map Cell.addr).reverse) .nil := by
    simpa [List.reverse_append,List.append_assoc] using s.backward
  have l := ((links_append ..).mp r).2.1
  have u := ((links_append ..).mp f).2.1
  exact ⟨by simpa only [reverseLast] using l,by simpa only [lastWord_head] using u⟩

/-- The code reads only the actual public locator and packet ports. The
decomposition of the old chain identifies its occurrence in the proof;
it does not supply either guard to the program. -/
theorem public_source (d : Bool) (s : (program d).machine.State) (root : ℕ) (pre post : List Cell) (old : Cell)
    (source : Thread s.heap root (pre++old::post)) (hdr : s.reg 9=.ptr root)
    (L : List Point) (reuse : Point → Option ℕ)
    (allowed : ∀ q∈L, ∀ i, reuse q=some i → ∃ row, s.heap.lookup i=some row ∧ row 0=.scalar q.1 ∧ row 1=.scalar q.2) :
    let P := program d
    let pk := P.marshalUsing s reuse L
    let st := P.start pk.state (if d then P.replaceRight else P.replaceLeft) (.ptr old.addr) pk.head
    ∃ (xs : List Cell) (n : Memory), xs.map Cell.point=L ∧ xs.map (fun q => (q.point,q.base))=pk.bases ∧
      Trace P.machine st ⟨final_ d,n.regs,n.heap⟩ (7*L.length+21) (s.heap.keys.card+2*L.length) ∧
      Result d ⟨st.reg,st.heap⟩ n root old.addr (lastAddr pre) (headAddr post) xs ∧
      Thread n.heap root (pre++xs++post) ∧
      (∀ q∈pre++xs++post, FingerTree.Code.read n.heap q.addr 0=some (.ptr q.base) ∧ Base n.heap q) := by
  dsimp only
  let P := program d
  let pk := P.marshalUsing s reuse L
  let st := P.start pk.state (start d) (.ptr old.addr) pk.head
  have entryEq : (if d then P.replaceRight else P.replaceLeft)=start d := by cases d <;> rfl
  rw [entryEq]
  obtain ⟨xs,data⟩ := decode_packet (code:=text_ d) (entry:=start d) s reuse L allowed
  change Decoded s pk L xs at data
  let m : Memory := ⟨st.reg,st.heap⟩
  have hstart : st=⟨start d,m.regs,m.heap⟩ := rfl
  have chain : Thread m.heap root (pre++old::post) := source.extend data.old
  have a := chain.neighbors
  have left : (lastAddr pre).getD root ∈ m.heap.keys := maybeLive chain (fun i hi => by
    rw [List.map_append]; exact List.mem_append_left _ (lastAddr_mem hi))
  have right : (headAddr post).getD root ∈ m.heap.keys := maybeLive chain (fun i hi => by
    rw [List.map_append,List.map_cons]; exact List.mem_append_right _ (.tail _ (headAddr_mem hi)))
  have startOld : m.regs 0=.ptr old.addr := by simp [m,st,Program.start,show P.port 0=(0 : Fin 10) from rfl,show P.port 1=(1 : Fin 10) from rfl,Function.update]
  have startFresh : m.regs 1=head xs := by simpa [m,st,Program.start,show P.port 1=(1 : Fin 10) from rfl] using data.head_eq.symm
  have startRoot : m.regs 9=.ptr root := by
    simp [m,st,Program.start,show P.port 0=(0 : Fin 10) from rfl,show P.port 1=(1 : Fin 10) from rfl,Function.update,data.registers,hdr]
  obtain ⟨n,walk,z⟩ := run d m root old.addr (lastAddr pre) (headAddr post) xs startOld startFresh startRoot a.1 a.2 data.chain left right
  have apart : (xs.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr) := by
    intro i fresh earlier
    apply data.fresh i fresh
    rcases List.mem_cons.mp earlier with eq|mem
    · obtain ⟨row,lk,_⟩ := fetch source.forward.1
      exact eq ▸ Finmap.mem_of_lookup_eq_some lk
    · exact source.cells.live _ mem
  have out := chain.replace data.chain apart z
  have size := data.size
  have len : xs.length=L.length := by simpa using congrArg List.length data.values
  refine ⟨xs,n,data.values,data.bases,?_,z,out,fun q h => Chain.hasPayload out.cells h⟩
  change Trace _ st _ _ _
  rw [hstart]
  exact walk.weaken (by omega) size

end DCH.Merger.Physical.SourceSplice
