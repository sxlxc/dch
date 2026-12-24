module

public import DCH.JoinDelete.ExtractorPrepare
public import DCH.JoinDelete.ExtractorPlacement
import Mathlib.Tactic

/-! Rebuild the complete merger at a proper extractor site and install
the public packet. The resulting cache retains both bridge directions
and is eligible for the next native edit. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {Q : Routine 16 9} {step : PhysicalStep Cache} {live : Point → Bool} {send : Bool}
  {m : Mem} {a : TraversalState Cache} {X : List Point} {parent node owner limit : ℕ}
  {pivot : Cell} {ps : List Point}

local notation "site_" => RebuildSite Q step live D send m a X parent node owner pivot ps limit
local notation "area_" => (vertexFinset (a.store∪X.toFinset))
local notation "promoted_" => (vertexFinset a.store∩area_)
local notation "atStart" => (loaded m node owner a.store X.toFinset)
private theorem base_ne_node {h : Storage} {c : Cell} {node w} (base : Base h c)
    (pointer : FingerTree.Code.read h node 1=some (ptr w)) : c.base≠node := by
  obtain ⟨r,lk,_,y⟩ := base
  intro same
  rw [←same] at pointer
  cases w <;> simp [FingerTree.Code.read,lk,y,ptr] at pointer


def operation (Q : Routine 16 9) := gate (.seq 0 (prepare Q) ExtractorInstall.program)


/-- The caller's rows are identified before building the new cache.
Keep this partition so that the next publication can use the same
locator stacks in the smaller subtree. -/
structure Origin (D : Physical.Directory) (root owner : ℕ) (outer : List Cell)
    (forest : Storage → TraversalState Cache → Prop) (h : Storage) (z : TraversalState Cache) : Prop where
  witness : ∃ (b : TraversalState Cache) (V : Finset Point) (cm : Cache) (tab : LocatorTable)
      (dir l r : ℕ) (A B out : List Cell) (es : List Item) (reg : Fin 10 → Word) (k : Storage) (low : Cell → Option ℕ),
    let I := inputsAt false b.store V
    z.tree=.fork b.tree (.leaf (UpperChain V)) cm tab ∧ (UpperChain V).toFinset=V ∧
    Disjoint b.store V ∧ Placed D outer owner h dir cm I tab ∧
    Ready ⟨reg,h⟩ I dir l r A B es ∧ Thread h owner out ∧ Thread h root outer ∧
    forest k b ∧ root∈k.keys ∧ Chain k 1 outer ∧ (∀c∈outer,ExtractorInstall.Lower k c (low c)) ∧
    ExtractorInstall.Changes k h root owner outer low ∧
    (∀i∈k.keys,i∉out.map Cell.addr ∧ i∉owned dir l r A B es) ∧
    (∀c∈outer,c.addr≠owner ∧ c.base≠owner ∧ c.base=D.base c.point ∧
      FingerTree.Code.read h c.addr 2=some (.ptr root)) ∧
    root≠owner ∧ FingerTree.Code.read h root 2=some (.scalar outer.length)

theorem run_origin (site : site_) (cacheState : Cache) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation Q).Runs m n (ForkPath.clock z-ForkPath.clock u) limit ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) step u z ∧ Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer n.heap z ∧
      Origin D parent owner site.outer site.rep n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent := by
  dsimp only
  let V := area_
  obtain ⟨w,b,k,kept,dir,l,r,left,right,out,entries,ans,renewal,mon,batch,sep,equal,after,made,own,cur⟩ :=
    prepare_runs site source size old vis need
  let h := k.heap
  let outer := site.outer
  have points := site.points
  have before := made.kept
  have ext := made.extra
  have ready := made.ready
  have separate := made.separate
  have reply : JoinVisibility.HullList D w.heap (a.store∪X.toFinset) out :=
    ⟨made.chain,made.points.trans ((inputsAt_visible ..).trans equal),fun c hc => (made.refs c hc).1⟩
  have handles : LocatorPublication.Published w.heap (locate entries) out := fun c hc => (made.refs c hc).2
  have leaf := made.output
  obtain ⟨_,_,_,outerThread,names,owns⟩ := site.results h b after
  have parentHull : JoinVisibility.HullList D h (a.store∪X.toFinset) outer := ⟨outerThread.cells,points,names⟩
  have fit := site.saved h b after
  obtain ⟨low,lower,apart⟩ := fit.slots
  have parentLive := Finmap.mem_of_lookup_eq_some (fetch fit.count_).choose_spec.1
  obtain ⟨first,ownerHead⟩ := fit.ownerHead
  have ownerLive := Finmap.mem_of_lookup_eq_some (fetch ownerHead).choose_spec.1
  have embed : Extends h w.heap := fun i row lk => ext i row (before i row lk)
  have nonempty : outer≠[] := by
    intro (empty : site.outer=[])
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
  obtain ⟨n,bound,install,posted,bindings,parents,leaves,bases,oldIds,thread,hull,packet,pivot_,root_,_keys,outside,rootFields,parentFields,coords⟩ :=
    ExtractorInstall.traced w embed parentHull reply low lower new_ handles atDir nonempty cur leaf own owns
      fit.count_ fit.held fit.saved ownerLive fit.distinct apart
  have slots := attached parents leaves bases (points.trans reply.points.symm) reply.handles bindings posted.occurrences handles
  have which (c) (hc : c∈out) : c.base∈outer.map Cell.base := by
    obtain ⟨q,hq,pt⟩ := List.mem_map.mp (points ▸ reply.points ▸ List.mem_map_of_mem (f:=Cell.point) hc : c.point∈outer.map Cell.point)
    exact List.mem_map.mpr ⟨q,hq,(names q hq).trans ((congrArg D.base pt).trans (reply.handles c hc).symm)⟩
  have index (c) (hc : c∈out) : c.base∈h.keys := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (which c hc)
    obtain ⟨row,lk,_,_⟩ := (Chain.hasPayload outerThread.cells hq).2
    exact eq ▸ Finmap.mem_of_lookup_eq_some lk
  have head_ : FingerTree.Code.read h parent 1=some (ptr (headAddr outer)) := by
    have fwd := outerThread.forward.1;dsimp only [outer];cases e : site.outer <;> rw [e] at fwd <;> exact fwd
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
  have live := preserve_cache ready made.physical before ext outerThread.cells index lower parentLive ownerLive
    made.fresh made.private_ separate parents leaves bases oldIds outside coords noHeader
  have restored := ExtractorInstall.ready_after_install ready before ext outerThread.cells index lower parentLive ownerLive
    made.fresh made.private_ separate parents leaves bases oldIds outside coords noHeader
  obtain ⟨held,nr,no,waiting⟩ := site.pending h b low after lower
  have dis : pivot.point∉site.outer.map Cell.point := by
    rw [points];exact fun here => absent (upperVertices_subset _ (mem_upperChain.mp here))
  have walk := Routine.seq_runs 0 renewal install
  have executed := rebuild_runs (.seq 0 (prepare Q) ExtractorInstall.program) m n source counts need walk
  have len : site.outer.length=V.card := by simpa [chain_length,V] using congrArg List.length points
  have inner : (newlyVisible a.store b.store).length≤(vertexFinset b.store).card := by
    rw [newlyVisible_length];exact Finset.card_le_card Finset.sdiff_subset
  have moved := Finset.card_le_card (Finset.inter_subset_right (s₁:=vertexFinset a.store) (s₂:=V))
  let tab : LocatorTable := ⟨locate entries,publicOps.read ans.state⟩
  have call : publicOps.create (UpperChain b.store) (UpperChain V) ans := made.logical
  have check := CheckRun.rebuild (f:=.branch true f .leaf) (c:=a) (X:=X)
    (m:=cacheState) (loc:=table) need batch call tab
  have installed : Placed D site.outer owner n.heap dir ans.state (inputsAt false b.store V) tab :=
    ⟨⟨⟨⟨made.rep,l,r,left,right,live⟩,funded made.logical,disjoint_sources false sep,
        (inputsAt_visible ..).trans (equal.trans (upperChain_vertices _).symm)⟩,
        points.trans ((inputsAt_visible ..).trans equal).symm,slots⟩,
        ⟨_,l,r,left,right,entries,out,rfl,restored,live,thread,
          reply.points.trans (upperChain_vertices _).symm,reply.handles,
          links_below parents leaves (points.trans reply.points.symm) posted.occurrences,
          apart_rows ready ownerLive outerThread.cells made.fresh made.private_ made.separate⟩⟩
  refine ⟨n,_,executed.mono ?_ (max_le size (max_le le_rfl renewal.output_size)),?_,check,
    ⟨b,ans,dir,l,r,left,right,entries,bound,out,rfl,sep,
      installed,
      ⟨_,restored⟩,posted,thread,hull,changes.parentThread outerThread headerFields original,parents,leaves,
      h,low,after,lower,changes,headerFields,original⟩,
    ⟨b,V,ans.state,tab,dir,l,r,left,right,out,entries,_,h,low,rfl,?_,sep,installed,restored,thread,
      changes.parentThread outerThread headerFields original,after,parentLive,outerThread.cells,lower,changes,?_,?_,
      fit.distinct,(headerFields 2 (by decide)).trans fit.count_⟩,
    fun yes => packet ▸ changes.packet (waiting yes),pivot_,changes.detached held nr no outerThread.cells lower dis,root_⟩
  case refine_3 => unfold V;rw [upperChain_vertices,upperChain_toFinset]
  case refine_4 =>
    intro i hi
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
    refine ⟨fun mem => made.separate _ mem (Finmap.mem_of_lookup_eq_some (before _ _ lk)),?_⟩
    intro bad
    rcases List.mem_append.mp bad with rest|hand
    · rcases List.mem_append.mp rest with header|src
      · exact made.private_ _ (List.mem_append_left _ header) hi
      · exact made.fresh _ src hi
    · exact made.private_ _ (List.mem_append_right _ hand) hi
  case refine_5 =>
    intro c hc
    exact ⟨(apart c hc _ (by simp)).2,(apart c hc _ (by simp)).2,names c hc,
      (original _ (List.mem_map_of_mem hc) _ (by decide) (by decide)).trans (owns c hc)⟩
  all_goals
    simp only [ForkPath.clock,unitCost,chain_length,upperChain_vertices] at mon ⊢
    dsimp only [outer,V] at len moved ⊢
    omega

theorem run (site : site_) (cacheState : Cache) (table : LocatorTable) (f : Form)
    (source : m.reg 12=.ptr parent) (size : m.size≤limit) (counts : Counts m.heap parent node owner a.store X.toFinset)
    (old : Disjoint a.store X.toFinset) (vis : X.toFinset⊆vertexFinset (a.store∪X.toFinset)) (need : needsExtraction a.store X.toFinset)
    (absent : pivot.point∉a.store∪X.toFinset) :
    let u : TraversalState Cache := ⟨.fork a.tree (.leaf X) cacheState table,a.mergerTime,a.mergerUnits⟩
    ∃ n z,(operation Q).Runs m n (ForkPath.clock z-ForkPath.clock u) limit ∧ ForkPath.clock u≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) step u z ∧ Rebuilt (Placed D site.outer owner) publicOps D site.rep a X parent owner site.outer n.heap z ∧
      (send=true → Packet D n.heap ps (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧ Detached D n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr parent := by
  obtain ⟨n,z,walk,mon,check,reb,_,rest⟩ := run_origin site cacheState table f source size counts old vis need absent
  exact ⟨n,z,walk,mon,check,reb,rest⟩

theorem forget_mount {rep_ outer z}
    (reb : Rebuilt (Placed D outer owner) publicOps D rep_ a X parent owner outer h z) :
    Rebuilt (Fresh D) publicOps D rep_ a X parent owner outer h z := by
  obtain ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,pair,rest⟩ := reb.layout
  exact ⟨b,ans,dir,l,r,A,B,es,bound,out,eq,sep,pair.toFresh,rest⟩

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
