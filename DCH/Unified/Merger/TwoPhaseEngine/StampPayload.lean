module
public import DCH.Unified.Merger.TwoPhaseEngine.StampLines
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp PhysMergerStep Historical Overlay Filter CutList SideQueue Opening
open SplitterFast (fastSplitter)
open scoped Classical

/-- The physical data needed to prepare a stationary job. A closed tree
retains its old coloring and an open tree retains its two fingers. -/
structure StampedPayload (x : Data) (sd : Bool) (out : Heap) (site : SiteData)
    (l r : Word) : Prop where
  storage : CertRefine.Seed.Contains site.storage out
  header : ∃ p q w, out.lookup site.addr = some (siteRow site p q l r w) ∧
    Opening.Represents site p q
  closed : site.closed = true →
    ∃ c, fastSplitter.closed site.handle site.entries c site.splitterPhi site.storage
  flags : Handoff.flags site = (.scalar (Candidate.closedCode sd),.scalar (Candidate.openCode sd))
  lines : ∀ line, line ∈ site.lo.line ∨ line ∈ site.hi.line →
    out.lookup line.addr = some (lineRow line)
  plain : site.owner = none
  length : site.keys.length = site.inner.length
  inner : site.inner.Sublist (x.lane sd)

variable {n : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource n I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y : State} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {work peak : ℕ}
  {site : SiteData} {o h out : Heap} {l r : Word}

theorem OpenOrder.stamped_payload (order : OpenOrder e v y hist m gone)
    (run : ReleasesAll (openStationary b) (routeStart e) v work peak gone)
    (sp : Split h o y.heap) (log : Stamped h out ((hist.map Prod.snd).map SiteData.addr) l r)
    (mem : site ∈ stream false hist) :
    StampedPayload scan.x (!b) out site l r := by
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,placed⟩ := batch.source mem
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
  have src := (e.live z ((collect e.rows).symm.subset (List.mem_append_left _ mz))).2
  obtain ⟨archive,plain,pol⟩ := e.toSlab.archive mz
  obtain ⟨_,graph⟩ := scan.graph
  have inner := ((graph.resident (!b)).trees z archive).1
  have full : site ∈ hist.map Prod.snd :=
    (collect hist).symm.subset (List.mem_append_left _ mem)
  have addr := List.mem_map_of_mem (f:=SiteData.addr) full
  have id := order.ids ▸ addr
  refine ⟨?_,?_,?_,?_,fun _ hit => order.stamped_lines run sp log mem hit,
    ch.owner.trans plain,?_,?_⟩
  · obtain ⟨_,_,_,nd⟩ := order.frame
    have sep := (List.nodup_append.mp ((split_all _).nodup_iff.mp nd)).2.2
    intro i row rd
    have store : i ∈ contentKeys site :=
      List.mem_append_right _ (Finset.mem_toList.mpr
        (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))
    have off : i ∉ (hist.map Prod.snd).map SiteData.addr := by
      intro collision
      obtain ⟨u,mu,eq⟩ := List.mem_map.mp collision
      exact sep _ (List.mem_flatMap.mpr ⟨u,mu,List.mem_cons_self⟩) _
        (List.mem_flatMap.mpr ⟨site,full,store⟩) eq
    rw [log.away _ off]
    apply (swapSplit sp).read
    rw [order.order.away _ (by rwa [←order.ids])]
    exact placed.stored i row rd
  · obtain ⟨p,q,rd,tree⟩ := placed.rows
    obtain ⟨w,lk⟩ := order.order.rows _ id _ rd.site
    refine ⟨p,q,w,(log.lookup _ addr ((swapSplit sp).read lk)).trans ?_,tree⟩
    congr 1
    funext j
    fin_cases j <;> rfl
  · intro cl
    rw [ch.retained cl]
    exact src.tree
  · rw [ch.flags]
    change z.polarity = !b at pol
    simp only [Handoff.flags,SiteData.flags,reset,pol]
    rfl
  · rw [ch.payload.1,ch.payload.2]
    exact src.length
  rw [ch.payload.1]
  exact inner

theorem OpenOrder.stamped_reverse (order : OpenOrder e v y hist m gone)
    (sp : Split h o y.heap) (log : Stamped h out ((hist.map Prod.snd).map SiteData.addr) l r)
    (mem : site ∈ stream true hist) :
    site.owner = none ∧ ClosedSite scan.x out site := by
  obtain ⟨plain,cl⟩ := order.reverse_closed _ mem
  rw [order.reverse] at mem
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mem
  have src : ClosedSite scan.x y.heap z :=
    ⟨cl.closed,cl.length,cl.tree,cl.stored,cl.lo,cl.hi⟩
  have carry : ClosedSite scan.x h z := by
    apply closed_transfer src
    intro i mi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (content_live src mi)
    exact ((swapSplit sp).read rd).trans rd.symm
  rw [order.ids] at log
  have live := e.toSlab.move_site (h:=out) (both_mem (e.toSlab.archive mz).1) carry
    (fun i off => log.away i (fun hit => off (e.toSlab.header_sub hit)))
  exact ⟨plain,live.closed,live.length,live.tree,live.stored,live.lo,live.hi⟩

variable {x : Data} {sd : Bool} {base : Heap}

/-- The old coloring matters only for a splitter which stayed closed.
For an open splitter the two fingers come from the opening itself. -/
theorem StampedPayload.header_ready (info : StampedPayload x sd out site l r)
    (closed : site.closed = true → fastSplitter.closed site.handle site.entries
      (CertRefine.SplitterIO.allBoth _) site.splitterPhi site.storage)
    (cur : ∃ a b, Direct.Cursors base l r a b)
    (p q left right w : Word) (rd : out.lookup site.addr = some (siteRow site p q left right w)) :
    (if site.closed then fastSplitter.closed site.handle site.entries
      (CertRefine.SplitterIO.allBoth _) site.splitterPhi site.storage
    else ∃ n, FingerTree24SplitJoin.Rep site.handle p q site.entries n site.storage ∧
      site.splitterPhi = fastSplitter.openPhi site.entries n) ∧
    ∃ a b, Direct.Cursors base left right a b := by
  obtain ⟨a',b',_,read,tree⟩ := info.header
  have eq := Option.some.inj (rd.symm.trans read)
  have a : p = a' := congrFun eq 0
  have b : q = b' := congrFun eq 1
  have c : left = l := congrFun eq 7
  have d : right = r := congrFun eq 8
  rw [a,b,c,d]
  refine ⟨?_,cur⟩
  split
  · exact closed ‹_›
  rw [Opening.Represents,ite_eq_right ‹_›] at tree
  exact tree

end DCH.Unified.Merger.TwoPhaseEngine
