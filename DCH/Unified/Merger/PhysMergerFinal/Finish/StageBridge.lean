module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Inventory
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Legacy
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Route
import Mathlib.Tactic

/-! Use the staged spine and crossing witnesses with the exact-prefix
interface. Archive states need only agree on the two exterior words.
The exterior and newly threaded chain may come from different heaps. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open WireToBack
open BackChain (BackChainWidth Preparation prepWork loadWork)
open CrossingWire (WireStore Item wireCrossingsRoutine)
open GuardWindowBridge.Schedule (Event)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

variable {es : List Event} {d₀ f₀ : Heap} {back : Fin BackChainWidth → Word}
  {t : WireStore} {ps : List Item} {A work : ℕ}


/-- The cursor, filtered scan and budget needed by the current back end. -/
def CheckedWindow (d : Directory)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (u' : Name) (p : Plan) (w : SpineBack.Window) :=
  ∀ y base core tab, Repair d I J K G q u u' p y base →
    Transfer side job.x y tab w I J K G h job.ext p.frame p.frame (w.clean core) →
    (∀ᶠ t in levels, DisjointCoreBack.Renewal p job.x y (painted t I K) (painted t J G) t) →
    Selective.Starts y w J G ∧ Selective.Local y w J G ∧
    ∀ scale, Locality y w I J G L p scale →
      Selective.work w + 1 ≤ localRate scale * (DisjointCoreBack.units I J L + w.sites.mid.length)

/-- A check for an existing spine certificate may use the repair, local
transfer, and renewal facts of its chosen output. -/
def CheckedRows (P : Invariant) (d : Directory)
    {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (u' : Name) (p : Plan) (w : SpineBack.Window) :=
  ∀ y base core tab, Repair d I J K G q u u' p y base →
    Transfer side job.x y tab w I J K G h job.ext p.frame p.frame (w.clean core) →
    (∀ᶠ t in levels, DisjointCoreBack.Renewal p job.x y (painted t I K) (painted t J G) t) →
    MaskData job y (fun _ => False) ∧ Tests job.x y I J K G ∧ P.holds y J G ∧
      Selective.Starts y w J G ∧ Selective.Local y w J G ∧
      ∀ scale, Locality y w I J G L p scale →
        Selective.work w + 1 ≤ localRate scale * (DisjointCoreBack.units I J L + w.sites.mid.length)

theorem Publication.of_input
    (a : SpineBackInput d root I K side q L J G flip u u' k front phase p f w)
    (old : a.old = job.x) (prior : a.prior = h)
    (left : w.left = job.l) (right : w.right = job.right)
    (contiguous : ∀ x g, Repair d I J K G q u u' p x g →
      IndexedHull.Interval p.hull (values d J G u') (delivered I J q) x)
    (clear : ∀ d, w.dirty d = [])
    (pricing : P.pricing = ordinary)
    (checks : CheckedRows P d job u' p w) :
    ∃ a : Publication P d k front phase job u' p w, a.committed = a.run.t.heap ∧
      a.run.log = (fun _ => .nil) ∧ a.run.book = (fun _ => .nil) ∧ ∀ t, a.setup.accepts t := by
  obtain ⟨run,joined,nil,blank⟩ := Join.of_stages a.toStages
  obtain ⟨core,y,base,placed,tab,scale,sp,b,placement,mask,slots,index,hits,balance,
    transfer,routes,locality,fees,renewal⟩ := a.rows _ _ _ joined
  obtain ⟨tracks,tape⟩ := sp.read joined a.isolated a.toStages
  have ports := inventory_ports a.siteFrame joined sp b.layout placement mask
    transfer.order (dirtySub transfer.lanes transfer.paths)
  have fresh := transfer.inner.move a.hand.newSpine
  have hand := handoff (p:=p) left right fresh
  have outer := line_ports hand.exterior (transfer.outer.move a.hand.exterior)
  rw [old,prior] at transfer
  have moved : Transfer side job.x y tab w I J K G h job.ext p.frame p.frame (w.clean core) :=
    ⟨transfer.order,transfer.lanes,transfer.paths,transfer.owners,transfer.ends,transfer.caches,transfer.support,
      outer,line_ports fresh fresh,transfer.contacts⟩
  rw [old] at renewal
  obtain ⟨pack,tests,extra,start,local_,paid⟩ := checks y base core tab b moved renewal
  obtain ⟨base',placed',mount,place,entry⟩ := publish_of_repair a.edit b a.root (contiguous _ _ b) tracks
    placement mask slots index hits hand ports moved routes
  exact ⟨⟨run,run.t.heap,left,right,fresh,a.stored,a.root,a.events,core,tracks,tape,y,base',placed',tab,
    mount,place,slots,index,hits,balance,Repair.idle clear entry,start,local_,scale,locality,
    .inl ⟨pricing,paid _ locality,a.old,a.price.ge,fees⟩,.inl ⟨renewal,tests⟩,extra,pack⟩,rfl,nil,blank,fun _ => trivial⟩

theorem Staged.of_continuation
    (a : Continuation d root I K side q L J G flip u u' k front phase f w es t ps back)
    (free : a.regs ∘ Repair.patchSlot = fun _ => .nil)
    (sweep : a.regs ∘ Repair.sweepSlot = fun _ => .nil)
    (idle : ∀ r : Join a.p, Repair.Transition flip a.p.hull.pre a.regs r.t.heap r.t.heap)
    {d' c : Heap} (wire : CrossingWire.Output t es d₀ f₀ d' c ps)
    (entry : work ≤ front + (phase+a.phaseExtra) + A*units I J L)
    (old : a.spine.old = job.x) (prior : a.spine.prior = h)
    (left : w.left = job.l) (right : w.right = job.right)
    (contiguous : ∀ x g, Repair d I J K G q u u' a.p x g →
      IndexedHull.Interval a.p.hull (values d J G u') (delivered I J q) x)
    (clear : ∀ d, w.dirty d = [])
    (pricing : P.pricing = ordinary)
    (checks : CheckedRows P d job u' a.p w) :
    Nonempty (Staged P d k A work job es t ps
      (backInput (w:=w) a.left a.right a.spine.saved a.west a.east a.regs a.dst).reg) := by
  obtain ⟨pub,untouched,nil,blank,accept⟩ := Publication.of_input a.spine old prior left right contiguous clear pricing checks
  have window : BackPrep.windowPorts w a.spine.saved = BackPrep.windowPorts w (saved job) := by
    rw [BackPrep.windowPorts,BackPrep.windowPorts,a.spine.hand.after,a.spine.hand.before,
      pub.hand.after,pub.hand.before]
  refine ⟨a.p,w,u',front,phase+a.phaseExtra,entry,pub,a.events,a.boxes wire,a.prepRegs,
    a.left,a.right,a.leftPlan,a.rightPlan,a.west,a.east,a.westOrder,a.eastOrder,
    a.westReady,a.eastReady,a.staged,a.regs,?_,accept _,a.dst,?_⟩
  · rw [untouched]; exact ⟨free.trans nil.symm,by rw [blank,Margin.payload_blank];exact sweep,idle _⟩
  intro i _
  unfold backInput BackPrep.sourcePorts
  rw [window]


end DCH.Unified.Merger.PhysMergerFinal.Finish
