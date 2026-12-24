module

public import DCH.JoinDelete.Singleton
import Mathlib.Tactic

/-! Execute public deletion on a freshly constructed singleton. The
public handle resolves through the counted leaf without any merger or
recursive-call assumption. The emptied header and retired slot are
accounted for in an arbitrary surrounding heap. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.Singleton
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem Code)
open scoped Classical

def directory (root base slot : ℕ) : Directory := ⟨fun _ => base,fun _ => root,fun _ => some slot⟩
def initial (σ : Type) (p : Point) : TraversalState σ := ⟨.leaf [p],0,0⟩
def finalState (σ : Type) : TraversalState σ := ⟨.leaf [],0,1⟩

private theorem canonical (p : Point) : UpperChain {p}=[p] := by
  have vertex : p∈vertexFinset {p} := mem_vertexFinset.mpr
    ((upperVertex_iff_erase (Finset.mem_singleton_self p)).mpr (by simp))
  have vertices : vertexFinset {p}={p} := Finset.Subset.antisymm
    (fun _ hv => upperVertices_subset _ (mem_vertexFinset.mp hv)) (Finset.singleton_subset_iff.mpr vertex)
  simp [UpperChain,vertices]

structure Empty (h : Storage) (root base slot : ℕ) (p : Point) : Prop where
  leaf : Thread h root []
  count : FingerTree.Code.read h root 2=some (.scalar 0)
  gone : slot∉h.keys
  coordinates : Base h ⟨slot,base,p⟩
  marked : FingerTree.Code.read h base 3=some (.ptr base)
  hidden : FingerTree.Code.read h base 4=some .nil
  top : FingerTree.Code.read h base 5=some .nil
  bottom : FingerTree.Code.read h base 6=some .nil

theorem delete_runs {σ} (ops : Operations σ) (m : Mem) (p : Point) {root base slot}
    (ready : Ready m.heap root base slot p) (handle : m.reg 0=.ptr base) :
    ∃ n,(RootDelete.erase CountedLeaf.remove).Runs m n 1062 m.size ∧ Empty n.heap root base slot p ∧
      n.heap.keys=m.heap.keys.erase slot ∧ (∀ i,i≠root → i≠base → i≠slot → n.heap.lookup i=m.heap.lookup i) ∧
      RootDelete.PublicResult ops .leaf (fun _ => true) (directory root base slot) (initial σ p) (finalState σ) p true [] n := by
  let d := directory root base slot
  let a := initial σ p
  let z := finalState σ
  let v : Cell := ⟨slot,base,p⟩
  let h := RootDelete.marked m.heap base
  let br := Function.update (Function.update (baseRecord p root base slot) 3 (.ptr base)) 4 .nil
  have distinct := ready.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  obtain ⟨⟨rb,rs⟩,bs,_⟩ := distinct
  have marked : h=m.heap.insert base br := by simp [h,RootDelete.marked,setField,ready.point,br]
  have keep (i) (notBase : i≠base) : h.lookup i=m.heap.lookup i := by simp [marked,Finmap.lookup_insert_of_ne,notBase]
  have oldRoot := (keep root rb).trans ready.header
  have oldSlot := (keep slot (Ne.symm bs)).trans ready.occurrence
  have oldBase : h.lookup base=some br := marked ▸ Finmap.lookup_insert ..
  have th : Thread h root [v] := by
    refine ⟨⟨?_,?_,trivial⟩,⟨?_,?_,trivial⟩,by simpa [v] using rs,_,oldSlot,rfl,rfl,⟨_,oldBase,rfl,rfl⟩,trivial⟩ <;>
      simp [v,FingerTree.Code.read,oldRoot,oldSlot,rootRecord,slotRecord,blank,nextAt,Function.update]
  have start : a.store={p} := by simp [a,initial,TraversalState.store,Node.store]
  have vis : p∈UpperChain a.store := by rw [start,canonical];simp
  have flag_ : FingerTree.Code.read m.heap (d.base p) 4=some (flag (d.base p) (decide (p∈UpperChain a.store))) := by
    simp [d,directory,vis,FingerTree.Code.read,ready.point,baseRecord,baseRow,flag,Function.update]
  have top_ : FingerTree.Code.read h base 5=some (.ptr slot) := by simp [FingerTree.Code.read,oldBase,br,baseRecord,baseRow,Function.update]
  have node : FingerTree.Code.read h slot 2=some (.ptr root) := by simp [FingerTree.Code.read,oldSlot,slotRecord]
  let logical : σ→Inputs→LocatorTable→Prop := fun _ _ _ => True
  let zero : σ→ℕ := fun _ => 0
  let extra := fun k (b : TraversalState σ) (L : List Point) =>
    (CountedLeaf.Cut h k root [] [] v ∧ b=z) ∧ RootDelete.Charge .leaf logical zero 0 (fun _ => true) a p b L
  have paid := CountedLeaf.paid_entry ops (markBit (fun _ => true) p) d true logical zero 0 m.size h [] [] v 0 0 root th
    (by simp [FingerTree.Code.read,oldRoot,rootRecord]) (by simp [v,canonical]) (by rfl)
    (by simp [v,FingerTree.Code.read,oldBase,br,baseRecord,Function.update]) (by simp [v,FingerTree.Code.read,oldSlot,slotRecord,blank,Function.update])
  have entry : RootDelete.RootFrame CountedLeaf.remove ops .leaf (fun _ => true) d a p h root slot m.size extra := paid.root_frame
  obtain ⟨n,b,hit,L,run,facts,receipt⟩ := RootDelete.erase_with_frame m a p m.size (by intro _ _;rfl) le_rfl handle flag_ extra
    (fun _ => ⟨root,slot,top_,node,entry⟩)
  have found : hit=true := facts.visible.mpr (by simp [livePoints,start,canonical])
  subst hit
  obtain ⟨k,i,top,⟨⟨cut,rfl⟩,_,finished⟩,reveal⟩ := receipt
  obtain rfl : slot=i := Word.ptr.inj (Option.some.inj (top_.symm.trans top))
  have none_ : L=[] := by
    have eq := finished.report
    have empty : UpperChain z.store=[] := List.eq_nil_iff_forall_not_mem.mpr (fun q hq => by
      have mem := upperVertices_subset _ (mem_upperChain.mp hq)
      simp [z,finalState,TraversalState.store,Node.store] at mem)
    simpa [newlyVisible,empty] using eq
  subst L
  have final (i) : n.heap.lookup i=(unwound k base slot).lookup i := by simpa [d,directory] using reveal.fields i
  have hdr : n.heap.lookup root=k.lookup root := (final root).trans (by simp [unwound,setField,rs,Finmap.lookup_erase_ne];split <;> simp_all [Finmap.lookup_insert_of_ne])
  have froot (f) : FingerTree.Code.read n.heap root f=FingerTree.Code.read k root f := by simp [FingerTree.Code.read,hdr]
  have keys : n.heap.keys=m.heap.keys.erase slot := by rw [reveal.keys,cut.keys];simp [h,RootDelete.marked,set_keys]
  have payload := cut.payload v (Chain.hasPayload th.cells List.mem_cons_self)
  obtain ⟨row,lk,x,y⟩ := payload.2
  have baseEnd : n.heap.lookup base=some (Function.update row 5 .nil) := (final base).trans (by
    change k.lookup base=some row at lk
    simp [unwound,setField,lk,Finmap.lookup_erase_ne bs])
  have baseField (f : Fin 9) (notFive : f≠5) : FingerTree.Code.read n.heap base f=FingerTree.Code.read k base f := by
    change k.lookup base=some row at lk
    simp [FingerTree.Code.read,baseEnd,lk,Function.update_of_ne notFive]
  have mark3 := (baseField 3 (by decide)).trans ((cut.fields base 3 (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans
    (show FingerTree.Code.read h base 3=some (.ptr base) by simp [FingerTree.Code.read,oldBase,br,Function.update]))
  have mark4 := (baseField 4 (by decide)).trans ((cut.fields base 4 (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans
    (show FingerTree.Code.read h base 4=some .nil by simp [FingerTree.Code.read,oldBase,br,Function.update]))
  have post : Empty n.heap root base slot p := ⟨⟨⟨(froot 1).trans cut.thread.forward.1,trivial⟩,⟨(froot 8).trans cut.thread.backward.1,trivial⟩,
    by simp,trivial⟩,(froot 2).trans (by simpa using cut.count),keys ▸ Finset.notMem_erase _ _,⟨_,baseEnd,x,y⟩,
    mark3,mark4,by simp [FingerTree.Code.read,baseEnd],(baseField 6 (by decide)).trans cut.inverse⟩
  refine ⟨n,run.mono (by change 1024-0+5*0+38≤1062;decide) le_rfl,post,keys,?_,facts⟩
  intro i nr nb ns
  have final_ : n.heap.lookup i=k.lookup i := (final i).trans (by
    simp [unwound,setField,Finmap.lookup_erase_ne ns];split <;> simp_all [Finmap.lookup_insert_of_ne])
  have away : i∉v.base::root::(([] : List Cell)++v::[]).map Cell.addr := by simp [v,nr,nb,ns]
  rw [final_,←keep i nb]
  cases old : h.lookup i with
  | none =>
    cases here : k.lookup i with
    | none => rfl
    | some row =>
      have eq := cut.outside i away 0
      simp [FingerTree.Code.read,here,old] at eq
  | some row => exact SharedHandle.Creation.lookup_of_fields fun f => (cut.outside i away f).trans (by simp [FingerTree.Code.read,old])

def useHandle : Code := assign (.copy 3 0)
def makeDelete : Routine 16 9 := .seq 0 program (.seq 0 (useHandle.code 0) (RootDelete.erase CountedLeaf.remove))

/-- From raw coordinates through a public handle to the empty leaf. Exactly
the stable base and the leaf header survive, and every input row is intact. -/
theorem make_delete_runs {σ} (ops : Operations σ) (m : Mem) (p : Point)
    (x : m.reg 0=.scalar p.1) (y : m.reg 1=.scalar p.2) :
    ∃ n root base slot,makeDelete.Runs m n 1097 (m.size+3) ∧ Empty n.heap root base slot p ∧
      n.heap.keys=insert base (insert root m.heap.keys) ∧ Extends m.heap n.heap ∧
      (∀ i∈[root,base,slot],i∉m.heap.keys) ∧ [root,base,slot].Nodup ∧
      RootDelete.PublicResult ops .leaf (fun _ => true) (directory root base slot) (initial σ p) (finalState σ) p true [] n := by
  obtain ⟨k,root,base,slot,make,ready,extension,keys,absent,_,handle,_⟩ := program_runs m p x y
  let w := k.put 0 (.ptr base)
  have move : useHandle.exec k=some w := by simp [useHandle,assign,Script.exec,Atom.exec,Assignment.eval,handle,w]
  obtain ⟨n,cut,empty,size,away,facts⟩ := delete_runs ops w p ready (by simp [w,Store.put])
  have distinct := ready.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  obtain ⟨⟨_,rs⟩,bs,_⟩ := distinct
  have freshSlot : slot∉m.heap.keys := absent _ (by simp)
  refine ⟨n,root,base,slot,(Routine.seq_runs 0 make (Routine.seq_runs 0 (useHandle.sound 0 move).1 cut)).mono ?_ ?_,
    empty,?_,?_,absent,ready.distinct,facts⟩
  · decide
  · have bound := make.output_size
    change max (m.size+3) (max k.size k.size)≤m.size+3
    omega
  · rw [size];change k.heap.keys.erase slot=_;rw [keys]
    ext i
    by_cases hit : i=slot
    · subst i;simp [Ne.symm rs,Ne.symm bs,freshSlot]
    · simp [hit]
  · intro i row lk
    have old := Finmap.mem_of_lookup_eq_some lk
    have distinctFrom (j) (mem : j∈[root,base,slot]) : i≠j := fun eq => absent _ mem (eq ▸ old)
    rw [away i (distinctFrom _ (by simp)) (distinctFrom _ (by simp)) (distinctFrom _ (by simp))]
    exact extension i row lk

end DCH.JoinDelete.Physical.Singleton
