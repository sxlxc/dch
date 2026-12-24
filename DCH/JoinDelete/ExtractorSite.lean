module

public import DCH.JoinDelete.ExtractorPaid
import Mathlib.Tactic

/-! The local data needed to reopen a proper extractor after a checked
deletion. The old representation provides the actual strict-child call,
scratch links and private records. Installation reconstructs the caller's
report and pivot in the final heap. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

/-- All physical data available when a proper fork exceeds its density
threshold. The region containing the recursive child may also retain
pending rows belonging to ancestors. -/
structure RebuildSite (Q : Routine 16 9) (step : PhysicalStep σ) (live : Point→Bool) (d : Directory) (send : Bool)
    (m : Mem) (a : TraversalState σ) (X : List Point) (parent node owner : ℕ) (pivot : Cell) (ps : List Point) (limit : ℕ) where
  rep : Storage→TraversalState σ→Prop
  cap : ℕ
  outer : List Cell
  oldDir : ℕ
  oldL : ℕ
  oldR : ℕ
  A : List Cell
  B : List Cell
  entries : List Item
  child : ExtractorMove.FullChild Q step rep live clock 24 cap node owner X.toFinset outer
  first : FingerTree.Code.read m.heap parent 1=some (head outer)
  directory : FingerTree.Code.read m.heap parent 0=some (.ptr oldDir)
  cache : let start := loaded m node owner a.store X.toFinset
    let s := armed start parent node owner oldDir outer
    SharedHandle.Creation.Ready ⟨(Store.base (K:=6) s).reg,s.heap⟩ (inputsAt false a.store X.toFinset) oldDir oldL oldR A B entries
  pre : let start := loaded m node owner a.store X.toFinset
    let h := (armed start parent node owner oldDir outer).heap
    let gone := Reclaim.privateRows oldDir oldL oldR (locate entries) A B++addresses A B
    let k := Reclaim.erased h gone
    rep k a ∧ ExtractorMove.View k outer X.toFinset owner ∧ m.size≤cap+gone.toFinset.card
  results : ∀ h b,rep h b → ∃ left,Thread h node left ∧ JoinVisibility.HullList d h b.store left ∧ Thread h parent outer ∧
    (∀ c∈outer,c.base=d.base c.point) ∧ ∀ c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr parent)
  saved : ∀ h b,rep h b → SavedParent h parent owner outer.length pivot.addr (m.reg 0) outer
  pending : ∀ h b low,rep h b → (∀ c∈outer,ExtractorInstall.Lower h c (low c)) →
    Detached d h pivot.point pivot.addr ∧ pivot.addr≠parent ∧ pivot.addr≠owner ∧
      (send=true → ExtractorInstall.HeldPacket d h parent owner outer low ps (m.reg 0))
  points : outer.map Cell.point=UpperChain (a.store∪X.toFinset)
  room : ∀ h b,rep h b → cap+3*(3*(vertexFinset a.store∩vertexFinset (a.store∪X.toFinset)).card+
    (newlyVisible a.store b.store).length)+3≤limit

/-- The result of folding the newly published two-level layout over the
smaller child's final forest. Both threads and the complete new cache
belong to the same heap. -/
structure Rebuilt (resident : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (ops : Operations σ) (d : Directory)
    (rep : Storage→TraversalState σ→Prop) (a : TraversalState σ) (X : List Point) (parent owner : ℕ) (outer : List Cell)
    (h : Storage) (z : TraversalState σ) : Prop where
  layout : let V := vertexFinset (a.store∪X.toFinset)
    ∃ (b : TraversalState σ) (ans : CallResult σ) (dir l r : ℕ) (A B : List Cell) (es : List Item) (bound : List ExtractorInstall.Binding) (out : List Cell),
      let loc' : LocatorTable := ⟨locate es,ops.read ans.state⟩
      z=⟨.fork b.tree (.leaf (UpperChain V)) ans.state loc',b.mergerTime+ans.time,
        b.mergerUnits+1+(UpperChain b.store).length+(UpperChain V).length⟩ ∧
      Disjoint b.store V ∧ resident h dir ans.state (inputsAt false b.store V) loc' ∧
      (∃ regs,SharedHandle.Creation.Ready ⟨regs,h⟩ (inputsAt false b.store V) dir l r A B es) ∧
      ExtractorInstall.Published h parent owner dir outer.length bound ∧ Thread h owner out ∧
      JoinVisibility.HullList d h (a.store∪X.toFinset) out ∧ Thread h parent outer ∧
      bound.map ExtractorInstall.Binding.parent=outer.map Cell.addr ∧ bound.map ExtractorInstall.Binding.leaf=out.map Cell.addr ∧
      ∃ k low,rep k b ∧ (∀ c∈outer,ExtractorInstall.Lower k c (low c)) ∧ ExtractorInstall.Changes k h parent owner outer low ∧
        (∀ j,j≠0 → FingerTree.Code.read h parent j=FingerTree.Code.read k parent j) ∧
        ∀ i∈outer.map Cell.addr,∀ j,j≠3 → j≠5 → FingerTree.Code.read h i j=FingerTree.Code.read k i j

theorem RebuildSite.run {σ Q} {step : PhysicalStep σ} {live d send m a X parent node owner pivot ps limit}
    (site : RebuildSite Q step live d send m a X parent node owner pivot ps limit) {ops : Operations σ} {resident}
    (create_ : CreateRefinement ops resident) (cacheState : σ) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState σ := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(gate (active Q)).Runs m n (clock z-clock u) limit ∧ clock u≤clock z ∧
      CheckRun ops (.branch true f .leaf) step u z ∧ Rebuilt resident ops d site.rep a X parent owner site.outer n.heap z ∧
      (send=true → Packet d n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent := by
  obtain ⟨n,b,ans,A,B,out,dir,l,r,es,bound,run,mon,check,_,sep,_,_,state,ready,published,leaf,hull,outer,parents,leaves,
    ⟨h,low,after,lower,changed,header_,original⟩,arg,pivot_,root⟩ :=
    active_runs create_ m a X cacheState table f counts source site.child site.first site.directory site.cache site.pre site.results site.saved
      site.points old vis need
  obtain ⟨held,nr,no,packet⟩ := site.pending h b low after lower
  have dis : pivot.point∉site.outer.map Cell.point := by
    rw [site.points];exact fun here => absent (upperVertices_subset _ (mem_upperChain.mp here))
  obtain ⟨_,_,_,parentThread,_,_⟩ := site.results h b after
  refine ⟨n,_,run.mono le_rfl (max_le size (site.room h b after)),mon,check,⟨b,ans,dir,l,r,A,B,es,bound,out,rfl,sep,state,ready,
    published,leaf,hull,outer,parents,leaves,h,low,after,lower,changed,header_,original⟩,?_,pivot_,changed.detached held nr no parentThread.cells lower dis,root⟩
  exact fun yes => arg ▸ changed.packet (packet yes)

end DCH.JoinDelete.Physical.ExtractorGate
