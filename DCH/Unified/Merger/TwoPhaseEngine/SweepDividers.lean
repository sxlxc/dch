module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}
variable {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base frame : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}
  {W : EdgeWindows S (discretize T H)} {item : Item S T H}
  {a b k : ℕ}

theorem History.divider_rows (hist : History h τ W base s prior items frame t done fresh a b k) :
    ∀ e ∈ fresh, DividerAt h frame e := by
  induction hist with
  | stop => simp
  | step one more ih =>
    intro e mem
    rcases List.mem_append.mp mem with m|m
    · exact ih _ m
    obtain ⟨_,reg⟩ := more.inventory
    cases one with
    | reverse => simp at m
    | @scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ physical _ =>
      exact (physical _ m).2.2.mono reg.keep

/-- Releasing the patch preserves each symbolic separator and its cache
reads. The separator addresses form a separate region below the sites. -/
theorem release_dividers {o f out final : Heap} {ids : List ℕ}
    (physical : ∀ e ∈ fresh, DividerAt h t.heap e)
    (part : Split t.heap o out) (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final (h ∪ f) (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    ∃ phy, Region final phy (ids ++ done.flatMap SiteData.ids) ∧
      Region phy (h ∪ f) (dividers fresh) ∧ (dividers fresh).Nodup ∧
      (fresh.map Event.slot).Disjoint (dividers fresh) ∧
      ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy e.query.sep e.query.z := by
  obtain ⟨phy,above,reg⟩ := rows.partition
  have key (i) (m : i ∈ dividers fresh) : i ∈ phy := (reg.domain _).mpr (.inl m)
  have inc : Seed.Contains h phy := fun _ _ rd => reg.keep _ _ (TieBookWrapper.leftRead rd)
  refine ⟨phy,above,reg,reg.unique,?_,?_⟩
  · intro i m n
    have slot : i ∈ Emit.eventHeap fresh := by
      rwa [←Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (key i n)
    exact slots.sep _ slot (Finmap.mem_of_lookup_eq_some (above.keep _ _ rd))
  intro e m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (key e.query.sep (List.mem_map_of_mem m))
  have big := (swapSplit part).read ((swapSplit slots).read (above.keep _ _ rd))
  exact ((physical _ m).move (rd.trans big.symm)).valid inc

theorem History.released_dividers {o f out final : Heap} {ids : List ℕ}
    (hist : History h τ W (o ∪ (h ∪ f)) s [] items t.heap t done fresh a b k)
    (part : Split t.heap o out) (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final (h ∪ f) (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    ∃ phy, Region final phy (ids ++ done.flatMap SiteData.ids) ∧
      Region phy (h ∪ f) (dividers fresh) ∧ (dividers fresh).Nodup ∧
      (fresh.map Event.slot).Disjoint (dividers fresh) ∧
      ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy e.query.sep e.query.z :=
  release_dividers hist.divider_rows part slots rows

theorem release_log {o out final : Heap} {ids : List ℕ}
    (physical : ∀ e ∈ fresh, DividerAt h t.heap e)
    (log : Contact.Log t.heap fresh) (part : Split t.heap o out)
    (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final base (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    Contact.Log out fresh := by
  refine ⟨log.unique,?_,?_,log.links⟩
  · intro e m
    have hit : e.slot ∈ Emit.eventHeap fresh := by
      rw [←Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
      exact List.mem_map_of_mem m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp hit
    have rd := slots.read lk
    exact rd.trans (((swapSplit part).read rd).symm.trans (log.live _ m))
  intro e m
  obtain ⟨_,_,_,ptr,_⟩ := physical _ m
  have hit := (rows.domain e.query.sep).mpr (.inl (List.mem_append_right _ (List.mem_map_of_mem m)))
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hit
  exact ⟨_,ptr,Finmap.mem_of_lookup_eq_some ((swapSplit slots).read rd)⟩

theorem History.released_log {o out final : Heap} {ids : List ℕ}
    (hist : History h τ W (o ∪ base) s [] items t.heap t done fresh a b k)
    (log : Contact.Log t.heap fresh) (part : Split t.heap o out)
    (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final base (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    Contact.Log out fresh :=
  release_log hist.divider_rows log part slots rows

theorem released_stream {out final phy : Heap} {pool : Finset Point} {es : Entries}
    (log : Contact.Log out fresh) (slots : Split out (Emit.eventHeap fresh) final)
    (inc : Seed.Contains phy final)
    (cert : ∀ e ∈ fresh, (∃ base, Schedule.Valid base pool es e) ∧ Nonempty (LocalSearch.Clipped phy e)) :
    LocalSearch.Stream (Emit.eventHeap fresh) phy pool es fresh := by
  have hit (i) (m : i ∈ fresh.map Event.slot) : i ∈ Emit.eventHeap fresh := by
    rwa [←Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
  have off (e : Event) (m : e ∈ fresh) : e.slot ∉ phy := by
    intro p
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp p
    exact slots.sep _ (hit _ (List.mem_map_of_mem m)) (Finmap.mem_of_lookup_eq_some (inc _ _ rd))
  apply (log.stream (fun e m => ⟨(cert e m).1,(cert e m).2,off e m⟩)).move
  intro i m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (hit i m)
  exact rd.trans (slots.read rd).symm

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
