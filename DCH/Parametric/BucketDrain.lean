module

public import DCH.Parametric.BucketReset
public import DCH.Parametric.BucketDetach
public import DCH.Parametric.BucketFootprint
import Mathlib.Tactic

/-! Detach the saved members and reclaim the resident in a single sweep.
The immutable saved list remains available for the redistribution pass. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry front names Cells)
open scoped Classical

theorem LinksChange.transition {c e D page point h k m db l} (old : Joint c e D page point h (db : State H).links m)
    (align : Aligned c page m db) (change_ : LinksChange c e h k l) :
    Transition c e D page point h k m m {db with links := l} := by
  have stable (r) (hr : r∈D) (j) (hj : j∈(m r).region r) : k.lookup j=h.lookup j :=
    change_.same j (fun mem => Finset.disjoint_right.mp old.apart (Finset.mem_biUnion.mpr ⟨r,hr,hj⟩) (Finset.mem_union_right _ mem))
  refine ⟨old.incidence change_.registry change_.closed change_.same,⟨align.injective,align.slots⟩,
    ⟨by rw [change_.keys],fun i _ hi => change_.same _ (fun m => hi (Finset.mem_union_right _ (Finset.mem_union_right _ m)))⟩,
    fun _ => rfl,fun r hr => stable _ hr _ (Finset.mem_insert_self ..),?_,fun _ _ => rfl,
    fun r hr => change_.same _ (descriptor_off c hr)⟩
  intro i hi;rw [stable _ hi (m i).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names])]

abbrev Full := Store 45 6
abbrev FullCode := Script 45 6

def retain : FullCode := ops [.assignment (.copy 0 43),.assignment (.copy 39 44)]
def drain : Routine 45 6 := .seq 42 (retain.code 42) (.seq 42 ((Walk.program detach).bank 2)
  (.seq 42 ((assign (.copy 43 0) : FullCode).code 42) (.seq 42 (reset.bank 6) ((assign (.copy 44 39) : FullCode).code 42))))

theorem drain_runs (s : Full) {hp : VerticalHeap H cost} {c e D page point db m u} (entries : List Entry) (ids : List ℕ)
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db) (head : Ref.head u∈c.nodes.live)
    (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) (xs : s.reg 39=front entries) (cells : Cells c s.heap entries)
    (order : entries.map Entry.site=ids.map Ref.line) (live : ∀i∈ids,Ref.line i∈c.nodes.live) (away : Disjoint (names entries) c.areaAll) :
    ∃t b,drain.Runs s t (47+147*ids.length+28*(m (page u)).image.points.card) s.size ∧
      Transition c e D page point s.heap t.heap m b ⟨(removeLinks db.links ids).ret,Function.update db.heaps u (SecondaryStore.empty hp)⟩ ∧
      ResidentFleet.assets D b≤ResidentFleet.assets D m ∧ t.reg 39=front entries ∧ t.reg 44=front entries := by
  let a := (s.put 43 (s.reg 0)).put 44 (s.reg 39)
  have init : retain.exec s=some a := by simp [retain,a,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  obtain ⟨v,walk,change_⟩ := detachAll_runs (a.base (K:=2)) entries ids old.registry old.closed xs cells order live away
  let z := v.extend (a.extra (K:=2))
  have first := (Walk.program detach).bank_runs (a.extra (K:=2)) walk
  rw [Store.extend_base] at first
  have prep := change_.transition old align
  let z' := z.put 0 (z.reg 43)
  have arg : (assign (.copy 43 0) : FullCode).exec z=some z' := rfl
  have addr : (z'.base (K:=6)).reg 0=.ptr (c.nodes.address (.head u)) := (Incremental.NeighborPayload.bank_high (K:=2) a v 43 (by decide)).trans ptr
  obtain ⟨w,b,run,done_,credit,_⟩ := reset_runs (z'.base (K:=6)) (hp:=hp) prep.joint align head addr
  let t := w.extend (z'.extra (K:=6))
  have second := reset.bank_runs (z'.extra (K:=6)) run
  rw [Store.extend_base] at second
  have finish_ := ((assign (.copy 44 39) : FullCode).sound 42 (s:=t) (t:=t.put 39 (t.reg 44)) rfl).1
  have full := Routine.seq_runs 42 (retain.sound 42 init).1 (Routine.seq_runs 42 first
    (Routine.seq_runs 42 ((assign (.copy 43 0) : FullCode).sound 42 arg).1 (Routine.seq_runs 42 second finish_)))
  have size : z.size=s.size := congrArg Finset.card change_.keys
  have last : t.size≤z.size := run.output_size
  have save : t.reg 44=front entries := (Incremental.NeighborPayload.bank_high (K:=6) z' w 44 (by decide)).trans
    ((Incremental.NeighborPayload.bank_high (K:=2) a v 44 (by decide)).trans xs)
  exact ⟨_,b,full.mono (by change 4+1+((147*_+6)+1+(1+1+((31+28*_)+1+1)))≤_;omega)
    (by change max s.size (max s.size (max z.size (max z.size t.size)))≤_;omega),
    prep.trans done_,credit,save,save⟩

end DCH.IntervalTree.BucketMemory.Native
