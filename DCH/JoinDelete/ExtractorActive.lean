module

public import DCH.JoinDelete.ExtractorFrame
import Mathlib.Tactic

/-! A failed density check executes reclamation, recursive deletion on the
smaller child, native creation, installation, and public return. The
logical Create call is tied to the exact native output, time, and peak. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

def active (Q : Routine 16 9) := Routine.seq 0 (renew Q) ExtractorInstall.program

/-- Embedding of the actual shared-heap Create evaluation in the caller's
merger interface. Only the abstract state is chosen by the refinement. -/
def CreateRefinement (ops : Operations σ) (resident : Storage→ℕ→σ→Inputs→LocatorTable→Prop) : Prop :=
  ∀ (input : Memory) (reply : CallResult SharedHandle.Creation.program.machine.State) (I : Inputs) dir l r A B entries h,
    input.regs 0=head A → input.regs 1=head B → Chain input.heap 1 A → Chain input.heap 1 B →
    SharedHandle.Creation.program.evaluates ⟨SharedHandle.Creation.createStart,input.regs,input.heap⟩ reply →
    reply.output=I.visible.map (locate entries) →
    SharedHandle.Creation.Ready ⟨reply.state.reg,h⟩ I dir l r A B entries →
    ∃ state,ops.create I.left I.right ⟨state,reply.output,reply.time,reply.peak⟩ ∧
      resident h dir state I ⟨locate entries,ops.read state⟩

/-- Header, slot and base ownership that survives every strict-child move.
The root holds the report and pivot while all registers belong to callees. -/
structure SavedParent (h : Storage) (root owner count pivot : ℕ) (report : Word) (outer : List Cell) : Prop where
  count_ : FingerTree.Code.read h root 2=some (.scalar count)
  held : FingerTree.Code.read h root 6=some report
  saved : FingerTree.Code.read h root 7=some (.ptr pivot)
  ownerHead : ∃ a,FingerTree.Code.read h owner 1=some (ptr a)
  distinct : root≠owner
  slots : ∃ low : Cell→Option ℕ,(∀ c∈outer,ExtractorInstall.Lower h c (low c)) ∧
    ∀ c∈outer,∀ i∈[c.addr,c.base]++(low c).toList,i≠root ∧ i≠owner

private theorem base_ne_node {h : Storage} {c : Cell} {node w} (base : Base h c)
    (pointer : FingerTree.Code.read h node 1=some (ptr w)) : c.base≠node := by
  obtain ⟨r,lk,_,y⟩ := base
  intro same
  rw [←same] at pointer
  cases w <;> simp [FingerTree.Code.read,lk,y,ptr] at pointer

/-- The child representation identifies its own hull and the permanent
outer slots in its *actual* moved heap. The new physical cache, handle
table, and extractor leaf are rebuilt by this call. -/
theorem active_runs {σ Q} {step : PhysicalStep σ} {rep live d cap node owner parent outer}
    {ops : Operations σ} {resident} (create_ : CreateRefinement ops resident)
    (m : Mem) (a : TraversalState σ) (X : List Point) (cacheState : σ) (table : LocatorTable) (f : Form)
    {oldDir oldL oldR A B es pivot report} (counts : Counts m.heap parent node owner a.store X.toFinset)
    (atRoot : m.reg 12=.ptr parent)
    (child : ExtractorMove.FullChild Q step rep live clock 24 cap node owner X.toFinset outer)
    (outerHead : FingerTree.Code.read m.heap parent 1=some (head outer))
    (directory : FingerTree.Code.read m.heap parent 0=some (.ptr oldDir))
    (cache : let start := loaded m node owner a.store X.toFinset
      let s := armed start parent node owner oldDir outer
      SharedHandle.Creation.Ready ⟨(Store.base (K:=6) s).reg,s.heap⟩ (inputsAt false a.store X.toFinset) oldDir oldL oldR A B es)
    (pre : let start := loaded m node owner a.store X.toFinset
      let h := (armed start parent node owner oldDir outer).heap
      let gone := Reclaim.privateRows oldDir oldL oldR (locate es) A B++addresses A B
      let k := Reclaim.erased h gone
      rep k a ∧ ExtractorMove.View k outer X.toFinset owner ∧ m.size≤cap+gone.toFinset.card)
    (results : ∀ h b,rep h b → ∃ left,Thread h node left ∧ JoinVisibility.HullList d h b.store left ∧ Thread h parent outer ∧
      (∀ c∈outer,c.base=d.base c.point) ∧ ∀ c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr parent))
    (saved : ∀ h b,rep h b → SavedParent h parent owner outer.length pivot report outer)
    (points : outer.map Cell.point=UpperChain (a.store∪X.toFinset))
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset) :
    let V := vertexFinset (a.store∪X.toFinset)
    let initial : TraversalState σ := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ (n : Mem) (b : TraversalState σ) (ans : CallResult σ) (A' B' out : List Cell) (dir l r : ℕ)
      (entries : List Item) (bound : List ExtractorInstall.Binding),
      let loc' : LocatorTable := ⟨locate entries,ops.read ans.state⟩
      let z : TraversalState σ := ⟨.fork b.tree (.leaf (UpperChain V)) ans.state loc',b.mergerTime+ans.time,
        b.mergerUnits+1+(UpperChain b.store).length+(UpperChain V).length⟩
      (gate (active Q)).Runs m n (clock z-clock initial)
        (max m.size (cap+3*(3*(vertexFinset a.store∩V).card+(newlyVisible a.store b.store).length)+3)) ∧
      clock initial≤clock z ∧ CheckRun ops (.branch true f .leaf) step initial z ∧
      MoveRun step a (extractList a.store X.toFinset) b ∧ Disjoint b.store V ∧ UpperChain (b.store∪V)=UpperChain initial.store ∧
      ops.create (UpperChain b.store) (UpperChain V) ans ∧ resident n.heap dir ans.state (inputsAt false b.store V) loc' ∧
      (∃ regs,SharedHandle.Creation.Ready ⟨regs,n.heap⟩ (inputsAt false b.store V) dir l r A' B' entries) ∧
      ExtractorInstall.Published n.heap parent owner dir outer.length bound ∧
      Thread n.heap owner out ∧ JoinVisibility.HullList d n.heap initial.store out ∧
      Thread n.heap parent outer ∧ bound.map ExtractorInstall.Binding.parent=outer.map Cell.addr ∧
      bound.map ExtractorInstall.Binding.leaf=out.map Cell.addr ∧
      (∃ h low,rep h b ∧ (∀ c∈outer,ExtractorInstall.Lower h c (low c)) ∧
        ExtractorInstall.Changes h n.heap parent owner outer low ∧
        (∀ j,j≠0 → FingerTree.Code.read n.heap parent j=FingerTree.Code.read h parent j) ∧
        ∀ i∈outer.map Cell.addr,∀ j,j≠3 → j≠5 → FingerTree.Code.read n.heap i j=FingerTree.Code.read h i j) ∧
      n.reg 0=report ∧ n.reg 2=.ptr pivot ∧ n.reg 12=.ptr parent := by
  dsimp only
  let s := loaded m node owner a.store X.toFinset
  let V := vertexFinset (a.store∪X.toFinset)
  have root : s.reg 12=.ptr parent := by simpa [s,loaded,Store.put,Function.update] using atRoot
  obtain ⟨w,b,kept,left,right,out,dir,l,r,entries,h,renewal,mon,batch,sep,equal,after,before,ext,ready,leaf,reply,handles,
      separate,_,shells,core,receipt,own,_,cur⟩ :=
    renew_runs child s a root (by simp [s,loaded,Store.put,Function.update]) (by simp [s,loaded,Store.put,Function.update])
      outerHead directory cache pre results points old vis need
  obtain ⟨_,_,_,outerThread,names,owns⟩ := results h b after
  have parentHull : JoinVisibility.HullList d h (a.store∪X.toFinset) outer := ⟨outerThread.cells,points,names⟩
  have fit := saved h b after
  obtain ⟨low,lower,apart⟩ := fit.slots
  have parentLive := Finmap.mem_of_lookup_eq_some (fetch fit.count_).choose_spec.1
  obtain ⟨first,ownerHead⟩ := fit.ownerHead
  have ownerLive := Finmap.mem_of_lookup_eq_some (fetch ownerHead).choose_spec.1
  have embed : Extends h w.heap := fun i row lk => ext i row (before i row lk)
  have nonempty : outer≠[] := by
    intro empty
    have size := congrArg List.length points
    simp only [empty,List.map_nil,List.length_nil,chain_length] at size
    unfold needsExtraction at need;omega
  have new_ (c) (hc : c∈out) (live_ : c.addr∈h.keys) : False := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live_))
    exact separate _ (List.mem_map_of_mem hc) (Finmap.mem_of_lookup_eq_some (before _ _ lk))
  have atDir (c) (hc : c∈out) : FingerTree.Code.read w.heap (locate entries c.point) 8=some (.ptr dir) := by
    obtain ⟨q,hq,pt⟩ := ready.find (d:=true) (p:=c.point) (by
      change c.point∈UpperChain V
      rw [show UpperChain V=UpperChain (a.store∪X.toFinset) from upperChain_vertices _]
      exact reply.points ▸ List.mem_map_of_mem hc)
    obtain ⟨e,he,_,_,address⟩ := ready.members hq
    exact SourceSplice.Extends.read ext (by rw [←pt,address];exact (ready.refs e he).2.2.1)
  obtain ⟨n,bound,install,posted,parents,leaves,bases,oldIds,thread,hull,packet,pivot_,root_,_keys,outside,rootFields,parentFields,coords⟩ :=
    ExtractorInstall.from_hulls w embed parentHull reply low lower new_ handles atDir nonempty cur leaf own owns
      fit.count_ fit.held fit.saved ownerLive fit.distinct apart
  have which (c) (hc : c∈out) : c.base∈outer.map Cell.base := by
    obtain ⟨q,hq,pt⟩ := List.mem_map.mp (points ▸ reply.points ▸ List.mem_map_of_mem (f:=Cell.point) hc : c.point∈outer.map Cell.point)
    exact List.mem_map.mpr ⟨q,hq,(names q hq).trans ((congrArg d.base pt).trans (reply.handles c hc).symm)⟩
  have index (c) (hc : c∈out) : c.base∈h.keys := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (which c hc)
    obtain ⟨row,lk,_,_⟩ := (Chain.hasPayload outerThread.cells hq).2
    exact eq ▸ Finmap.mem_of_lookup_eq_some lk
  have head_ : FingerTree.Code.read h parent 1=some (ptr (headAddr outer)) := by
    have fwd := outerThread.forward.1;cases outer <;> exact fwd
  have changes := ExtractorInstall.installation_changes embed ⟨_,head_⟩ ⟨_,ownerHead⟩ lower new_ which parents leaves bases oldIds outside coords
  have headerFields (j) (nr : j≠0) : FingerTree.Code.read n.heap parent j=FingerTree.Code.read h parent j := by
    obtain ⟨row,lk,_⟩ := fetch head_
    exact (rootFields j nr).trans (by simp [FingerTree.Code.read,embed _ _ lk,lk])
  have original (i) (hi : i∈outer.map Cell.addr) (j) (h3 : j≠3) (h5 : j≠5) :
      FingerTree.Code.read n.heap i j=FingerTree.Code.read h i j := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨row,lk,_⟩ := fetch (Chain.hasPayload outerThread.cells hq).1
    exact (parentFields _ hi _ h3 h5).trans (by simp [FingerTree.Code.read,embed _ _ lk,lk])
  have noHeader (c) (hc : c∈left++right) : c.base≠parent ∧ c.base≠owner := by
    have data : HasPayload kept.heap c := (List.mem_append.mp hc).elim
      (Chain.hasPayload ready.roots.leftSource.cells) (Chain.hasPayload ready.roots.rightSource.cells)
    exact ⟨base_ne_node data.2 (SourceSplice.Extends.read before head_),base_ne_node data.2 (SourceSplice.Extends.read before ownerHead)⟩
  have restored := ExtractorInstall.ready_after_install ready before ext outerThread.cells index lower parentLive ownerLive
    shells core separate parents leaves bases oldIds outside coords noHeader
  obtain ⟨input,response,lhs,rhs,one,two,ran,output,retn⟩ := receipt
  obtain ⟨state,logical,resident_⟩ := create_ input response _ dir l r left right entries n.heap lhs rhs one two ran output (by simpa only [retn] using restored)
  let ans : CallResult σ := ⟨state,response.output,response.time,response.peak⟩
  have call : ops.create (UpperChain b.store) (UpperChain V) ans := logical
  have walk := Routine.seq_runs 0 renewal install
  have executed := rebuild_runs (active Q) m n atRoot counts need walk
  have len : outer.length=V.card := by simpa [chain_length,V] using congrArg List.length points
  have inner : (newlyVisible a.store b.store).length≤(vertexFinset b.store).card := by
    rw [newlyVisible_length];exact Finset.card_le_card Finset.sdiff_subset
  have moved := Finset.card_le_card (Finset.inter_subset_right (s₁:=vertexFinset a.store) (s₂:=V))
  have endSize := renewal.output_size
  refine ⟨n,b,ans,left,right,out,dir,l,r,entries,bound,executed.mono ?_ ?_,?_,.rebuild (f:=.branch true f .leaf) (c:=a) (X:=X) (m:=cacheState) (loc:=table) need batch call _,batch,sep,equal,call,resident_,
    ⟨_,restored⟩,posted,thread,hull,changes.parentThread outerThread headerFields original,parents,leaves,
    ⟨h,low,after,lower,changes,headerFields,original⟩,packet,pivot_,root_⟩
  · simp only [clock,unitCost,chain_length,upperChain_vertices] at *
    change _≤b.mergerTime+ans.time+1024*(b.mergerUnits+1+(vertexFinset b.store).card+V.card)-
      (a.mergerTime+1024*a.mergerUnits)
    dsimp only [V] at *;omega
  · exact max_le (le_max_left ..) (max_le le_rfl endSize)
  · change clock a≤b.mergerTime+ans.time+1024*(b.mergerUnits+1+_+_)
    unfold clock unitCost at *;omega

end DCH.JoinDelete.Physical.ExtractorGate
