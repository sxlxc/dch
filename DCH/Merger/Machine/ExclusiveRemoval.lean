module

public import DCH.Merger.Machine.DisjointRegistration
public import DCH.Merger.Machine.RemovePrefix
import Mathlib.Tactic

/-! Register, splice, and retire using the already blank public packet on
disjoint post-sources. Direct registration allocates one public union handle
per new source occurrence and leaves the opposite-source cursor untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

def exclusivePrefix (d : Bool) := prepareWith d (Discovery.disjointProgram d)

theorem directGrowth (d : Bool) : PhaseCode.Pass true (Discovery.disjointProgram d).code := by
  apply PhaseCode.composition _ (PhaseCode.composition _ _)
  · exact PhaseCode.straight (by cases d <;> rfl)
  · apply PhaseCode.loop;apply PhaseCode.composition _ (PhaseCode.composition _ _)
    · exact PhaseCode.straight rfl
    · apply PhaseCode.flow (Register.blocks d);intro i;cases d <;> fin_cases i <;> rfl
    · exact PhaseCode.straight rfl
  · exact PhaseCode.straight rfl

/-- A legal absent packet runs in time independent of the opposite-chain
length, including all source-link writes and retirement of the old shell. -/
theorem splice_exclusive {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (blank : ∀q∈xs,FingerTree.Code.read m.heap q.addr 5=some .nil)
    (absent : ∀q∈xs,q.point∉I.side (!d)) :
    ∃ n u v ids old pre post, ((Discovery.disjointProgram d).seq (spliceF d)).Runs m v (29*xs.length+60) (m.heap.keys.card+xs.length) ∧
      Removal data old pre post u v n ids (Discovery.disjointProgram d) := by
  obtain ⟨u,ids,first,reg,count⟩ := Discovery.exclusive data.ready d p xs data.ext data.fresh blank data.chain data.arg data.head data.root absent
  obtain ⟨n,v,old,pre,post,_,early,out⟩ := prepare_from_both data legal gone _ (directGrowth d) _ first reg
  rw [count] at early
  exact ⟨n,u,v,ids,old,pre,post,early.weaken (by omega) le_rfl,out⟩

theorem prepare_exclusive {s m : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (blank : ∀q∈xs,FingerTree.Code.read m.heap q.addr 5=some .nil)
    (absent : ∀q∈xs,q.point∉I.side (!d)) :
    ∃ n u v ids old pre post, (exclusivePrefix d).Runs m n (29*xs.length+60) (m.heap.keys.card+xs.length) ∧
      Removal data old pre post u v n ids (Discovery.disjointProgram d) := by
  obtain ⟨u,ids,first,reg,count⟩ := Discovery.exclusive data.ready d p xs data.ext data.fresh blank data.chain data.arg data.head data.root absent
  obtain ⟨n,v,old,pre,post,full,out⟩ := prepare_from data legal gone _ (directGrowth d) _ first reg
  rw [count] at full
  exact ⟨n,u,v,ids,old,pre,post,full.weaken (by omega) le_rfl,out⟩

/-- The actual public allocator supplies the unused partner word and the
post-edit disjointness invariant supplies absence of every new partner. -/
theorem marshal_exclusive {N : ℕ} {a : Link.Bytecode N} {ca la ra : Fin N}
    {s : (withCode a).State} {I loc bs} (state : Native.Rep s I loc bs) (d : Bool) (p : Point)
    (L : List Point) (reuse : Point → Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → bs.owns I q i)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset) :
    let P := Branch.native a ca la ra
    let pk := P.marshalUsing s reuse L
    let m := Native.memory (P.start pk.state (if d then ra else la) (.ptr (loc.locate p)) pk.head)
    ∃ dir l r A B es xs, ∃ data : Native.Input (Native.memory s) m xs pk.bases I dir l r A B es d p L,
      ∃ n u v ids old pre post,(exclusivePrefix d).Runs m n (29*L.length+60) (m.heap.keys.card+L.length) ∧
        Removal data.openInput old pre post u v n ids (Discovery.disjointProgram d) := by
  obtain ⟨dir,l,r,A,B,es,xs,data,_,_,blank⟩ := Native.input_blank (ca:=ca) (la:=la) (ra:=ra) state d p L reuse policy
  obtain rfl := data.source.symm
  have absent := Discovery.packet_absent data.ready.legal legal gone dis
  obtain ⟨n,u,v,ids,old,pre,post,run,out⟩ := prepare_exclusive data.openInput legal gone blank absent
  exact ⟨dir,l,r,A,B,es,xs,data,n,u,v,ids,old,pre,post,by simpa only [List.length_map] using run,out⟩

end DCH.Merger.Physical.TwoSource
