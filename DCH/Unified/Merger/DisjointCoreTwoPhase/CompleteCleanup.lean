module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ContactTape
public import DCH.Unified.Merger.DisjointCoreTwoPhase.HitLinks
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PlanPublication
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule PerturbCmp Filter Emit DisjointCoreBack
open scoped Classical

def residentKeys (x : Data) (root : ℕ) (d : WindowData) (left right : List SiteData)
    (raw : List Event) :=
  (exteriorIds x root d ++ (left ++ right).flatMap SiteData.ids ++ dividers raw).toFinset

/-- Physical publication, with no unaccounted complement. Separator rows are
part of the event representation and remain live for the back search. -/
theorem cleanup_publishes_complete {s : State} {d : WindowData} {x : Data} {root : ℕ}
    {I J : Inputs} {K G : Finset Point} {side flip : Bool} {pivot : Point} {L : List Point}
    {dead frame phy base caller resident : Heap} {pool : Finset Point} {raw : List Event}
    {retired left right opened : List SiteData} {csp : ℕ}
    (edit : PerturbedEdit I K (!side) pivot L J G flip)
    (part : Split s.heap dead frame)
    (sites : Cleanup.RetiredSites dead (saved s retiredSlot) retired)
    (events : Split frame (eventHeap raw) base) (dir : Split base d.directory phy)
    (outside : Split phy resident caller) (keys : resident.keys = residentKeys x root d left right raw)
    (stream : LocalSearch.Stream frame phy pool d.entries raw)
    (head : saved s (Emit.source 3) = headE raw) (nd : (raw.map Event.slot).Nodup)
    (tape : DisjointCoreWindow.SavedTape d.directory (saved s (cell 33)) d.entries)
    (contacts : ∀ᶠ τ in levels, ∃ (w : GeometricWindow τ I J K G side pivot L flip x opened)
      (plan : w.model.Plan csp) (f : Word → Point), ContactTape (w:=w) plan raw f ∧
        ArchiveWindow.WrittenPair (w:=w.model) plan τ (if side then right else left)
          (if side then left else right))
    (ready : ∀ z ∈ left ++ right, Clean resident z)
    (lo : HitLinks resident x false left) (hi : HitLinks resident x true right) :
    let es := collect raw []
    ∃ t, Cleanup.finish.Runs s t (Cleanup.cost dead.keys.card raw.length) s.size ∧
      Hardware.Audited Cleanup.finish s t (Cleanup.cost dead.keys.card raw.length) s.size ∧
      Split t.heap (eventHeap es) (d.directory ∪ (resident ∪ caller)) ∧
      resident.keys = residentKeys x root d left right es ∧
      (∀ i ∈ dead, i ∉ t.heap) ∧
      (∀ i ∈ raw.map Event.slot, i ∉ es.map Event.slot → i ∉ t.heap) ∧
      t.size + raw.length + dead.keys.card = s.size + es.length ∧
      (∃ f, Nonempty (QueueInput (queueMem t) es f phy)) ∧ es.length ≤ 2*L.length+12 ∧
      Oriented x false left ∧ Oriented x true right ∧
      (∀ z ∈ left ++ right, ∃ row, t.heap.lookup z.addr = some row ∧
        row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil) ∧
      ∀ᶠ τ in levels, TwoPhaseOutput t τ (painted τ J G).left (painted τ J G).right
        (x.family τ false) (x.family τ true) left right es I J K G L := by
  intro es
  have geo : ∀ᶠ τ in levels, Occurrences raw τ (painted τ I K) (painted τ J G) := by
    filter_upwards [contacts] with τ h
    obtain ⟨_,_,_,trace,_⟩ := h
    exact trace.occurrences
  obtain ⟨pre,data,_⟩ := Cleanup.pending_of_lists part sites stream head nd geo tape events dir
  obtain ⟨t,go,split,queue,out,size⟩ := Cleanup.finish_exact edit pre data events
  have clean (z) (m : z ∈ left ++ right) : Clean t.heap z :=
    (ready z m).mono fun _ _ lk => (swapSplit split).read ((swapSplit dir).read (outside.read lk))
  refine ⟨t,go,Hardware.audited go,by rwa [← outside.eq,← dir.eq],?_,?_,?_,size,queue,out.small,lo.oriented,hi.oriented,
    fun z m => (clean z m).transient,?_⟩
  · rw [keys]
    ext i
    simp only [residentKeys,List.mem_toFinset,List.mem_append,es,collect_dividers stream out.stream]
  · intro i m hit
    apply part.sep i m
    rw [events.eq,Finmap.mem_union]
    rw [split.eq,Finmap.mem_union] at hit
    exact hit.imp_left (collect_subset raw i)
  · intro i m absent hit
    have old : i ∈ eventHeap raw := by rwa [← Finmap.mem_keys,event_keys,List.mem_toFinset]
    have off : i ∉ eventHeap es := by rwa [← Finmap.mem_keys,event_keys,List.mem_toFinset]
    rw [split.eq,Finmap.mem_union] at hit
    exact events.sep _ old (hit.resolve_left off)
  filter_upwards [contacts,edit.geometry] with τ trace ticket
  obtain ⟨_,_,_,_,rows⟩ := trace
  have legal : (painted τ J G).Legal := ticket.1.result ▸ ticket.1.edit.result
  obtain ⟨a,b⟩ := rows.publish (legal.side_canonical side) (legal.side_canonical (!side))
  obtain ⟨f,q⟩ := queue
  cases side
  · exact ⟨a.certified,b.certified,clean,⟨f,phy,q⟩,out.schedule,out.small⟩
  exact ⟨b.certified,a.certified,clean,⟨f,phy,q⟩,out.schedule,out.small⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
