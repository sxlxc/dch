module

public import DCH.JoinDelete.OwnedReclaim
import Mathlib.Tactic

/-! The failed extractor density check drives actual reclamation, recursive
moves, and creation on private copies of both operand lists. Their parents
retain their records and the root's previously cleaned report throughout
the creation. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open ExtractorMove (Mem Code)
open scoped Classical

def prepareRenew : Code := ops [.read 12 1 10,.assignment (.copy 4 11),.read 12 0 9,.write 12 6 0,.assignment (.copy 3 12)]
def renew (Q : Routine 16 9) : Routine 16 9 := .seq 0 (prepareRenew.code 0)
  (.seq 0 Reclaim.owned (.seq 0 (ExtractorMove.programFull Q) ExtractorSources.create))

private theorem moved_geometry {S X T : Finset Point} (old : Disjoint S X) (vis : X⊆vertexFinset (S∪X))
    (need : needsExtraction S X) (sub : T⊆S) (absent : Disjoint T (vertexFinset S∩vertexFinset (S∪X))) :
    let V := vertexFinset (S∪X)
    let P := vertexFinset S∩V
    Disjoint T V ∧ UpperChain (T∪V)=UpperChain (S∪X) ∧
      (vertexFinset T).card + V.card ≤3*P.card+(newlyVisible S T).length := by
  let V := vertexFinset (S∪X)
  let P := vertexFinset S ∩ V
  have split : X ∪ P=V := (extract_relocate S X old vis).2.1
  have dis : Disjoint T V := split ▸ Finset.disjoint_union_right.mpr ⟨old.mono_left sub,absent⟩
  have shr : T∪V⊆S∪X := Finset.union_subset (sub.trans Finset.subset_union_left)
    (fun _ hp => upperVertices_subset _ (mem_vertexFinset.mp hp))
  have clos := closure_eq_of_vertices_live shr (show V⊆T∪V from Finset.subset_union_right)
  have verts : vertexFinset (T∪V)=V := by ext p;simp only [V,mem_vertexFinset,upperVertices,clos]
  have charge := extractor_rebuild_charge S X T old vis need
  change (X∪P).card+(vertexFinset T).card<3*P.card+(vertexFinset T \ (vertexFinset S \ P)).card at charge
  have diff : vertexFinset T \ (vertexFinset S \ P)=vertexFinset T \ vertexFinset S := by
    ext q
    have no : q∈vertexFinset T → q∉P := fun hp => Finset.disjoint_left.mp absent (upperVertices_subset _ (mem_vertexFinset.mp hp))
    simp only [Finset.mem_sdiff];tauto
  rw [split,diff,←newlyVisible_length] at charge
  exact ⟨dis,by unfold UpperChain;rw [verts],by dsimp only [P,V] at charge;omega⟩

def armed (m : Mem) (parent child owner dir : ℕ) (outer : List Cell) : Mem :=
  ⟨((((m.put 10 (head outer)).put 11 (.ptr owner)).put 9 (.ptr dir)).put 12 (.ptr child)).reg,
    setField m.heap parent 6 (m.reg 0)⟩

/-- After reclaiming the designated old merger the forest frame supplies
the representation of the smaller child. The recursive move engine only
needs that child. Its newly exposed hull goes into private source copies. -/
theorem renew_runs {σ Q} {step : PhysicalStep σ} {rep live d extra cap node owner parent X outer}
    (child : ExtractorMove.FullChild Q step rep live clock extra cap node owner X outer)
    (m : Mem) (a : TraversalState σ) {oldDir oldL oldR A B es}
    (where_ : m.reg 12=.ptr parent) (childArg : m.reg 3=.ptr node) (ownerArg : m.reg 4=.ptr owner)
    (outerHead : FingerTree.Code.read m.heap parent 1=some (head outer))
    (directory : FingerTree.Code.read m.heap parent 0=some (.ptr oldDir))
    (cache : SharedHandle.Creation.Ready ⟨(Store.base (K:=6) (armed m parent node owner oldDir outer)).reg,
      (armed m parent node owner oldDir outer).heap⟩ (inputsAt false a.store X) oldDir oldL oldR A B es)
    (pre : let h := (armed m parent node owner oldDir outer).heap
      let gone := Reclaim.privateRows oldDir oldL oldR (SharedHandle.Alignment.locate es) A B++SharedHandle.Alignment.addresses A B
      let k := Reclaim.erased h gone
      rep k a ∧ ExtractorMove.View k outer X owner ∧ m.size≤cap+gone.toFinset.card)
    (results : ∀ h b,rep h b → ∃ left,Thread h node left ∧ JoinVisibility.HullList d h b.store left ∧ Thread h parent outer ∧
      (∀ c∈outer,c.base=d.base c.point) ∧ ∀ c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr parent))
    (points : outer.map Cell.point=UpperChain (a.store∪X))
    (old : Disjoint a.store X) (vis : X⊆vertexFinset (a.store∪X)) (need : needsExtraction a.store X) :
    let V := vertexFinset (a.store∪X)
    let P := vertexFinset a.store∩V
    ∃ n b retained left right out dir l r entries movedHeap,
      (renew Q).Runs m n ((445+2*extra)*P.card+127*(newlyVisible a.store b.store).length+205+(clock b-clock a))
        (max m.size (cap+3*(3*P.card+(newlyVisible a.store b.store).length)+3)) ∧
      clock a≤clock b ∧ MoveRun step a (extractList a.store X) b ∧ Disjoint b.store V ∧
      UpperChain (b.store∪V)=UpperChain (a.store∪X) ∧ rep movedHeap b ∧
      Extends movedHeap retained.heap ∧ Extends retained.heap n.heap ∧
      SharedHandle.Creation.Ready retained (inputsAt false b.store V) dir l r left right entries ∧
      n.reg 0=head out ∧ JoinVisibility.HullList d n.heap (a.store∪X) out ∧
      LocatorPublication.Published n.heap (SharedHandle.Alignment.locate entries) out ∧
      (∀ i∈out.map Cell.addr,i∉retained.heap.keys) ∧ (∀ i∉out.map Cell.addr,n.heap.lookup i=retained.heap.lookup i) ∧
      (∀ i∈SharedHandle.Alignment.addresses left right,i∉movedHeap.keys) ∧
      (∀ i∈[dir,l,r]++entries.map SharedHandle.Alignment.Item.addr,i∉movedHeap.keys) ∧
      MergerOutput.Created retained (inputsAt false b.store V) (SharedHandle.Alignment.locate entries) left right ∧
      n.reg 11=.ptr owner ∧ n.reg 12=.ptr node ∧ n.reg 15=head outer := by
  let u := armed m parent node owner oldDir outer
  obtain ⟨row,lk,first⟩ := fetch outerHead
  have old_ := by simpa [FingerTree.Code.read,lk] using directory
  have init : prepareRenew.exec m=some u := by
    simp [prepareRenew,ops,Script.exec,Atom.exec,Assignment.eval,where_,childArg,ownerArg,lk,first,old_,
      u,armed,setField,Store.put,Function.update]
  obtain ⟨unique,count⟩ := Reclaim.operand_bounds old vis need cache
  obtain ⟨w,clear_,heap,freed,_,cur,extNode,inner,_⟩ := Reclaim.owned_runs u cache unique
  have size : u.size=m.size := congrArg Finset.card (set_keys ..)
  obtain ⟨st,vw,space⟩ := pre
  obtain ⟨k,b,move,mon,used,ok,view,own,childNode,_,hd,batch,shr,absent⟩ :=
    ExtractorMove.programFull_runs child w a (heap ▸ st) (heap ▸ vw) (by omega) points old vis need cur extNode inner
  obtain ⟨xs,th,atChild,outerTh,bases,owns⟩ := results k.heap b ok
  have nonempty : outer≠[] := by
    intro empty
    have eq := congrArg List.length points
    simp only [empty,List.map_nil,List.length_nil,chain_length] at eq
    unfold needsExtraction at need;omega
  obtain ⟨c,cs,front⟩ := List.exists_cons_of_ne_nil nonempty
  let V := vertexFinset (a.store∪X)
  have atOuter : JoinVisibility.HullList d k.heap V outer := ⟨view.chain,points.trans (upperChain_vertices _).symm,bases⟩
  obtain ⟨n,retained,left,right,out,dir,l,r,entries,made,before,ext,ready,report,level,handles,separate,outside,private_,core,receipt,own',child',head'⟩ :=
    ExtractorSources.create_runs k d xs outer th outerTh atChild atOuter front (owns c (front ▸ List.mem_cons_self)) childNode hd
  obtain ⟨sep,equal,within⟩ := moved_geometry old vis need shr absent
  have lengthL : xs.length=(vertexFinset b.store).card := by simpa [chain_length] using congrArg List.length atChild.points
  have lengthR : outer.length=V.card := by simpa [V,chain_length] using congrArg List.length points
  dsimp only [V] at lengthR
  have go := Routine.seq_runs 0 (prepareRenew.sound 0 init).1 (Routine.seq_runs 0 clear_ (Routine.seq_runs 0 move made))
  refine ⟨n,b,retained,left,right,out,dir,l,r,entries,k.heap,go.mono ?_ ?_,mon,batch,sep,equal,ok,before,ext,ready,
    report,⟨level.chain,level.points.trans equal,level.handles⟩,handles,separate,outside,private_,core,receipt,own'.trans own,child',head'⟩
  · change 10+1+(12*(A.length+B.length)+49+1+((40+2*extra)*_+9+(clock b-clock a)+1+(127*(xs.length+outer.length)+134)))≤_
    simp only [Nat.add_mul] at *
    omega
  · omega

end DCH.JoinDelete.Physical.ExtractorGate
