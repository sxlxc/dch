module

public import DCH.Parametric.BucketRelease
import Mathlib.Tactic

/-! Native bucket cleanup implements the complete abstract transition:
enumerate once, unlink, reclaim once, reinsert by the current canonical
owners, and release the enumeration packet. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory Entry names front)
open scoped Classical

theorem Transition.population_le {c e D page point h k m b} {db other : State H}
    (initial : Aligned c page m db) (step : Transition c e D page point h k m b other)
    (bound : ∀u,(contents other u).card≤(contents db u).card) : capacity D b≤capacity D m := by
  apply Finset.sum_le_sum
  intro r _
  by_cases member : ∃u,Ref.head u∈c.nodes.live ∧ r=page u
  · obtain ⟨u,hu,rfl⟩ := member
    have a := congrArg Prod.fst (initial.slots _ hu)
    have z := congrArg Prod.fst (step.aligned.slots _ hu)
    change 2+7*(ResidentCommands.summary b (page u)).1.card≤2+7*(ResidentCommands.summary m (page u)).1.card
    rw [a,z];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (bound u)) _
  · have idle := step.dormant r (fun u hu eq => member ⟨u,hu,eq⟩)
    simp only [ResidentCommands.summary,idle,le_refl]

def clean : Routine 45 6 := .seq 42 clear (.seq 42 ((Walk.program (lookupRoute .canonical false)).bank 2) release)

theorem clean_runs (s : Full) {hp : VerticalHeap H cost} {c e D page point db m u}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db) (valid : Valid hp point db)
    (distinct : Distinct point db) (head : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u)))
    (cap : ℕ) (limit : ∀j,(contents (BucketMemory.clean hp point db u).ret j).card≤cap) :
    let n := db.links.actual.count u
    ∃t b k,clean.Runs s t k (overhead s.heap c D m+capacity D m+8*n+7+6*cap) ∧
      Transition c e D page point s.heap t.heap m b (BucketMemory.clean hp point db u).ret ∧
      k+ResidentFleet.assets D b≤ResidentFleet.assets D m+n*(relocateCost cap+196)+76 := by
  let cleared := (BucketMemory.clear hp db u).ret
  let ids := cleared.2
  obtain ⟨a,b,h,xs,first,saved,empty_,credit,ptr',archive⟩ := clear_runs s old align valid head ptr
  obtain ⟨v,_,nd,len,member,removed,_⟩ := clear_ok hp point db valid u
  change ids.length=db.links.actual.count u at len
  have xlen : xs.length=ids.length := by simpa [ids,cleared,BucketMemory.clear,Registry.Native.Lane.get] using congrArg List.length saved.order
  obtain ⟨cells,separate⟩ := Walk.cells_move saved.packet.body saved.free empty_.frame
  have free (i) (hi : i∈ids) : cleared.1.links.actual.owner i=none := by
    rw [show cleared.1.links.actual.owner i=_ from removed i,ite_eq_left ((member i).mp hi)]
  have active (i) (hi : i∈ids ∨ cleared.1.links.actual.owner i≠none) : db.links.actual.owner i≠none := by
    rcases hi with hit|alive
    · simp [(member i).mp hit]
    · rw [show cleared.1.links.actual.owner i=_ from removed i] at alive
      split_ifs at alive <;> simp_all
  have unique : Pending point cleared.1 ids := fun i hi j hj eq => distinct i j (active _ hi) (active _ hj) eq
  obtain ⟨w,z,k,rebuild,out,paid⟩ := replenishAll_runs (a.base (K:=2)) xs ids empty_.joint empty_.aligned v ptr' cells saved.order
    saved.live separate nd free unique cap limit
  let q := w.extend (a.extra (K:=2))
  have moving := (Walk.program (lookupRoute .canonical false)).bank_runs (a.extra (K:=2)) rebuild
  rw [Store.extend_base] at moving
  have reg : q.reg 44=front xs := (Incremental.NeighborPayload.bank_high (K:=2) a w 44 (by decide)).trans archive
  have allMoves := empty_.trans out
  obtain ⟨t,sweep,done_⟩ := snapshot_release q old saved allMoves reg
  have run := Routine.seq_runs 42 first (Routine.seq_runs 42 moving sweep)
  have bound (j) : (contents cleared.1 j).card≤(contents db j).card := by
    by_cases eq : j=u
    · simp [cleared,BucketMemory.clear,contents,eq,SecondaryStore.empty,Columns.Dictionary.contents]
    · simp [cleared,BucketMemory.clear,contents,eq]
  have room := Transition.population_le align empty_ bound
  have start : s.size≤overhead s.heap c D m+capacity D m := old.space
  have outside : overhead a.heap c D b=overhead s.heap c D m+ids.length := empty_.overhead_eq.trans (saved.overhead_eq.trans (by rw [xlen]))
  have peak : q.size≤overhead a.heap c D b+relocatePeak cap D b ids.length := rebuild.output_size
  refine ⟨t,z,(62+192*ids.length)+1+(k+1+(6+4*xs.length)),run.mono le_rfl ?_,done_,?_⟩
  · change max (s.size+ids.length) (max (overhead a.heap c D b+relocatePeak cap D b ids.length) q.size)≤_
    unfold relocatePeak at *;rw [outside] at *;rw [←len];omega
  · change k+ResidentFleet.assets D z≤ResidentFleet.assets D b+ids.length*relocateCost cap+6 at paid
    rw [←len,xlen,Nat.mul_add];omega

end DCH.IntervalTree.BucketMemory.Native
