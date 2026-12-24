module

public import DCH.Merger.Machine.CertificateSweepGeometry

/-! Native finite-event publication. Starting with the two point
threads, the program generates the sweep, tests every visited edge
pair, and publishes the resulting strictly ordered homogeneous keys. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
open PointerMachine FingerTree.Code SourceSplice Publish Overlay Set CertificateEventDelta
open scoped Classical

def rewind : Code := .seq (assign (.copy 26 36)) (assign (.clear 20))
def overlay : Routine R F := .seq 5 survey (.seq 5 (rewind.code 5) produce)
def overlayCost (n : ℕ) := (stepCost+2+(produceStep.cost+2))*n+14

/-- All finite crossings of the two input chains, without any input
event, band, pair proposal, or intersection ordinate. Each accepted
row still holds both original edges in fields 2, 3, 5 and 6. -/
theorem overlay_allocated {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (xs ys : List Cell) (s : Mem) (ac : Chain s.heap 1 xs) (bc : Chain s.heap 1 ys)
    (as_ : xs.map Cell.point=UpperChain S) (bs : ys.map Cell.point=UpperChain T)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (ps : List Proposal), overlay.Runs s t (overlayCost (xs.length+ys.length)) (s.size+xs.length+ys.length) ∧
      t.reg 20=Incidence.head (produced ps) ∧ Stream t.heap (produced ps) ∧
      (produced ps).Pairwise (fun a b => a.2<b.2) ∧ (addresses (produced ps)).Nodup ∧
      (∀ x, x∈(produced ps).map Prod.snd ↔ Graph (edges (UpperChain S)) (x,roof (UpperChain S) x) ∧
        Graph (edges (UpperChain T)) (x,roof (UpperChain S) x)) ∧
      (∀ p∈ps, SourcePair xs ys p) ∧ (∀ p∈ps, p.Stored t.heap) ∧ (∀ p∈ps,p.row∉s.heap.keys) ∧ (∀ a∈s.heap.keys, ∀ f,read t.heap a f=read s.heap a f) ∧
      t.heap.keys.card=s.size+ps.length ∧ ps.length≤xs.length+ys.length ∧ t.reg 38=s.reg 38 ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 := by
  obtain ⟨m,ps,first,history,path,roots,mk⟩ := run_anchored xs ys s ac bc x y start nil_ zero
  let a := (m.put 36 (m.reg 26)).put 20 .nil
  have reset : rewind.exec m=some a := rfl
  have lo (k : Reg) (safe : Reserved k) := mk k safe
  have n := lo 5 (by decide)
  have z := lo 19 (by decide)
  have stored (p) (mem : p∈ps) : p.Stored a.heap := history.stored _ mem
  obtain ⟨t,emit,keys,output,stream,frame,tk⟩ := produce_run ps a stored history.apart history.allocated.nodup
    history.links history.head_ (n.trans nil_) (z.trans zero) rfl
  have path' : ps.map info=(Overlay.sweep (edges (UpperChain S)) (edges (UpperChain T))).reverse := by simpa only [model,as_,bs] using path
  have strict := produced_strict (history_order (Overlay.edges_ordered (upperChain_increasing S)).2 (Overlay.edges_ordered (upperChain_increasing T)).2 path')
  have trace := Routine.seq_runs 5 first (Routine.seq_runs 5 (Script.sound _ 5 reset).1 emit)
  have count : ps.length≤xs.length+ys.length := by
    have eq := congrArg List.length path
    simp only [List.length_map,List.length_reverse] at eq
    have bound := sweep_linear (model xs) (model ys)
    simpa only [eq,model,edges_length,List.length_map] using bound
  have size : m.size=s.size+ps.length := by simpa [Store.size] using history.allocated.size
  have last : t.heap.keys.card=s.size+ps.length := (congrArg Finset.card keys).trans size
  have even (k : Reg) (low : k.val<40) (avoid : k∉[4,10,11,12,13,14,15,18,20,30,31,32,36,37])
      (still : Reserved k) (h20 : k≠20) (h36 : k≠36) : t.reg k=s.reg k :=
    (tk k low avoid).trans ((Function.update_of_ne h20 ..).trans ((Function.update_of_ne h36 ..).trans (lo k still)))
  refine ⟨t,ps,trace.mono ?_ ?_,output,stream,strict,produced_addresses history.allocated.nodup,
    fun q => (produced_columns ps q).trans (all_crossings gp dis path' q),roots,?_,fun p m => separate_nodes history.allocated p.row (List.mem_map_of_mem m),?_,last,count,
    even 38 (by decide) (by decide) (by decide) (by decide) (by decide),even 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    even 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    (even 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans nil_,
    (even 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero⟩
  · change (_*(_+_)+5)+1+(3+1+((produceStep.cost+2)*ps.length+4))≤_
    have bound := Nat.mul_le_mul_left (produceStep.cost+2) count
    let total := xs.length+ys.length
    have eq : overlayCost total=(stepCost+2)*total+(produceStep.cost+2)*total+14 := by unfold overlayCost;ring
    rw [eq];dsimp only [total];omega
  · change max (s.size+xs.length+ys.length) (max m.size m.size)≤_;omega
  · intro p mem
    have prev := history.stored p mem
    refine ⟨(frame _ 2 (.inr (by decide))).trans prev.a,(frame _ 3 (.inr (by decide))).trans prev.b,
      (frame _ 5 (.inr (by decide))).trans prev.c,(frame _ 6 (.inr (by decide))).trans prev.d,?_⟩
    intro i
    have safe := history.apart p mem i
    obtain ⟨sh,row,lk,xx,yy⟩ := prev.data i
    have xv : read t.heap (p.cells i).base 0=some (.scalar (p.cells i).point.1) :=
      (frame _ _ (.inl safe.2)).trans (by change read m.heap _ _=_;simp [FingerTree.Code.read,lk,xx])
    have yv : read t.heap (p.cells i).base 1=some (.scalar (p.cells i).point.2) :=
      (frame _ _ (.inl safe.2)).trans (by change read m.heap _ _=_;simp [FingerTree.Code.read,lk,yy])
    obtain ⟨rec,look,xx'⟩ := fetch xv
    exact ⟨(frame _ _ (.inl safe.1)).trans sh,rec,look,xx',by simpa [FingerTree.Code.read,look] using yv⟩
  · intro p mem f
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    exact (frame _ _ (.inl (fun h => separate_nodes history.allocated p h mem))).trans
      (by change read m.heap p f=read s.heap p f;simp [FingerTree.Code.read,lk,history.allocated.lookup lk])

theorem overlay_anchored {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (xs ys : List Cell) (s : Mem) (ac : Chain s.heap 1 xs) (bc : Chain s.heap 1 ys)
    (as_ : xs.map Cell.point=UpperChain S) (bs : ys.map Cell.point=UpperChain T)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (ps : List Proposal), overlay.Runs s t (overlayCost (xs.length+ys.length)) (s.size+xs.length+ys.length) ∧
      t.reg 20=Incidence.head (produced ps) ∧ Stream t.heap (produced ps) ∧
      (produced ps).Pairwise (fun a b => a.2<b.2) ∧ (addresses (produced ps)).Nodup ∧
      (∀ x, x∈(produced ps).map Prod.snd ↔ Graph (edges (UpperChain S)) (x,roof (UpperChain S) x) ∧
        Graph (edges (UpperChain T)) (x,roof (UpperChain S) x)) ∧
      (∀ p∈ps, SourcePair xs ys p) ∧ (∀ p∈ps, p.Stored t.heap) ∧ (∀ a∈s.heap.keys, ∀ f,read t.heap a f=read s.heap a f) ∧
      t.heap.keys.card=s.size+ps.length ∧ ps.length≤xs.length+ys.length ∧ t.reg 38=s.reg 38 ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 := by
  obtain ⟨t,ps,run,hdr,stream,order,unique,exact_,pairs,rows,_,frame,size,count,reg,pivot,guard,nil_,zero⟩ :=
    overlay_allocated gp dis xs ys s ac bc as_ bs x y start nil_ zero
  exact ⟨t,ps,run,hdr,stream,order,unique,exact_,pairs,rows,frame,size,count,reg,pivot,guard,nil_,zero⟩

theorem overlay_run {S T : Finset Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (xs ys : List Cell) (s : Mem) (ac : Chain s.heap 1 xs) (bc : Chain s.heap 1 ys)
    (as_ : xs.map Cell.point=UpperChain S) (bs : ys.map Cell.point=UpperChain T)
    (x : s.reg 22=head xs) (y : s.reg 24=head ys) (start : s.reg 26=.nil) (nil_ : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (ps : List Proposal), overlay.Runs s t (overlayCost (xs.length+ys.length)) (s.size+xs.length+ys.length) ∧
      t.reg 20=Incidence.head (produced ps) ∧ Stream t.heap (produced ps) ∧
      (produced ps).Pairwise (fun a b => a.2<b.2) ∧ (addresses (produced ps)).Nodup ∧
      (∀ x, x∈(produced ps).map Prod.snd ↔ Graph (edges (UpperChain S)) (x,roof (UpperChain S) x) ∧
        Graph (edges (UpperChain T)) (x,roof (UpperChain S) x)) ∧
      (∀ p∈ps, p.Stored t.heap) ∧ (∀ a∈s.heap.keys, ∀ f,read t.heap a f=read s.heap a f) ∧
      t.heap.keys.card=s.size+ps.length ∧ ps.length≤xs.length+ys.length ∧ t.reg 38=s.reg 38 ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 := by
  obtain ⟨t,ps,run,hdr,stream,order,unique,exact_,_,ports,frame,size,count,reg,pivot,guard,nil_,zero⟩ :=
    overlay_anchored gp dis xs ys s ac bc as_ bs x y start nil_ zero
  exact ⟨t,ps,run,hdr,stream,order,unique,exact_,ports,frame,size,count,reg,pivot,guard,nil_,zero⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference.Sweep
