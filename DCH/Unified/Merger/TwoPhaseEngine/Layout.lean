module
public import DCH.Unified.Merger.TwoPhaseEngine.Wire
public import DCH.Unified.Merger.TwoPhaseEngine.LocalRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ArchivePath CutList RetireQueue
variable {a : Slab τ (ofScan scan)} {k : Heap}

structure Layout (a : Slab τ (ofScan scan)) (k : Heap) : Prop where
  tape : ∃ core dir es, Split k core (dir ∪ f) ∧ dir.Disjoint f ∧
    SavedTape dir (scan.s.reg (Handoff.cell 33)) es ∧
    ∀ i ∈ a.footprint, i ∈ core
  keys : k.keys = scan.s.heap.keys
  away : ∀ i ∉ scan.x.both.map SiteData.addr, k.lookup i = scan.s.heap.lookup i
  paths : Chains k a.remaining
  line : SpineCore.Extract.line k a.exteriorSpine
  detached : ∀ z ∈ a.sites, k.lookup z.addr = some (siteRow z .nil .nil)
  ready : ∀ z ∈ a.sites, WindowQueue.Ready k z
  live : ∀ z ∈ a.sites, ClosedSite scan.x k z
  exterior : ∀ d, ∀ z ∈ a.ext d, ClosedSite scan.x k z
  decks : ∀ d, Deck k r d (scan.data.cuts d)

theorem Slab.arrange (a : Slab τ (ofScan scan)) (chains : Chains k (archives scan.data))
    (input : ∀ z ∈ a.sites, z.addr ∈ k ∧ ClosedSite scan.x k z) :
    ∃ g, g.keys = k.keys ∧
      (∀ i ∉ scan.x.both.map SiteData.addr, g.lookup i = k.lookup i) ∧
      Chains g a.remaining ∧ SpineCore.Extract.line g a.exteriorSpine ∧
      ∀ z ∈ a.sites, g.lookup z.addr = some (siteRow z .nil .nil) := by
  obtain ⟨m,tr⟩ := prune_trail chains a.ids
  rw [←a.remaining_eq] at tr
  obtain ⟨keys,c,line,away⟩ := wireSpine_spec (tr.chains chains) a.spine_nd a.spine_sub
  let w := wireSpine m a.exteriorSpine
  have eq : w.keys = k.keys := keys.trans tr.keys
  obtain ⟨final,fixed,headers⟩ := clearHeaders_spec (h:=w) a.distinct (by
    intro z hit
    rw [← Finmap.mem_keys,eq,Finmap.mem_keys]
    exact (input _ hit).1)
  have move {xs : List ℕ} {j : Fin 10} (p : Walk w j xs) (sub : xs ⊆ both a.remaining) :
      Walk (clearHeaders w a.sites) j xs :=
    p.move fun _ hit _ lk => ⟨_,(fixed _ (a.remaining_off (sub hit))).trans lk,rfl⟩
  refine ⟨_,final.trans eq,?_,⟨fun d => ⟨move (c.path d).1 ?_,move (c.path d).2 ?_⟩,c.unique⟩,
    ⟨move line.1 a.spine_sub,move line.2 (fun _ hit => a.spine_sub (List.mem_reverse.mp hit))⟩,headers⟩
  · intro i off
    have miss : i ∉ both (archives scan.data) := fun hit => off (oldHeaders scan hit)
    exact (fixed _ fun hit => off (a.header_sub hit)).trans
      ((away _ fun hit => miss (tr.sub hit)).trans (tr.same _ miss))
  · exact fun _ n => member_iff.mpr ⟨d,n⟩
  exact fun _ n => member_iff.mpr ⟨d,List.mem_reverse.mp n⟩

theorem Slab.content (a : Slab τ (ofScan scan)) (live : ∀ z ∈ a.sites, z.addr ∈ k ∧ ClosedSite scan.x k z) :
    ∀ i ∈ a.footprint, i ∈ k := by
  intro i m
  obtain ⟨z,mz,h⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp ((split_keys z).subset h) with ctrl|body
  · simp [controlKeys,(a.original mz).2] at ctrl
    rw [ctrl];exact (live _ mz).1
  exact content_live (live _ mz).2 body

theorem Slab.transportDeck (a : Slab τ (ofScan scan)) {g : Heap}
    (away : ∀ i ∉ scan.x.both.map SiteData.addr, g.lookup i = k.lookup i) (d : Bool)
    (deck : Deck k r d (scan.data.cuts d)) : Deck g r d (scan.data.cuts d) := by
  obtain ⟨_,graph,_⟩ := a.closed
  obtain ⟨_,rd,head⟩ := deck.header
  refine deck.move (fun i m => away i ?_) ⟨_,(away _ ?_).trans rd,head⟩
  · intro hit
    exact (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2 _
      (List.mem_append_right _ (cut_subset scan.scan.edit.edit.edit d m)) _ (in_sites (header_row hit)) rfl
  rw [←both_eq];exact root_out graph

end DCH.Unified.Merger.TwoPhaseEngine
