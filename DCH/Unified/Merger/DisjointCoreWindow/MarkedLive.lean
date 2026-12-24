module
public import DCH.Unified.Merger.DisjointCoreWindow.SiteSeparation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

theorem marked_safe {q : Loc}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (part : Split z.heap g (retained x a ∪ (saved ∪ f)))
    (clip : Clipped r x b gone t z core g)
    (m : q ∈ remaining x a.pivot) : Live z.heap q ∧ Safe x z.heap q := by
  obtain ⟨mq,ne⟩ := mem_remaining.mp m
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,_⟩ := st.history
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨k,_,e,o,_,frame,_⟩ := link.result
  obtain ⟨⟨_,cache,ptr⟩,u,⟨_,rd,inc,cut⟩,rec_⟩ := Live.embed frame (o.live (.inl m))
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  obtain ⟨_,⟨row,loc,six,_⟩,_⟩ := (old_rows st).2.2 q mq
  have src := tag_lane live log (loc_key mq)
  have off : q.addr ≠ (tab a.pivot).addr := by
    intro eq;rw [eq,tag_incident live log mp] at src;contradiction
  change q.addr ≠ (scrubIncident v (tab a.pivot)).addr at off
  have lk : (stripped a (scrubIncident v (tab a.pivot)) w).lookup q.addr = some row := by
    rw [stripped,Anchors.rest,Finmap.lookup_erase_ne ((live.graph.separate mq mp).2 ne).1,
      Finmap.lookup_erase_ne (live.graph.separate mq mp).1,Finmap.lookup_erase_ne
      (node_apart live.graph mq mp).1,Finmap.lookup_erase_ne off,loc]
  have miss : q.addr ∉ k := fun m => o.dis _ m (Finmap.mem_of_lookup_eq_some lk)
  obtain ⟨_,newrd,field,_⟩ := stable_link (a:=pins lo) (b:=pins hi) (e:=e)
    _ _ ((Finmap.lookup_union_right miss).trans lk)
  obtain rfl := Option.some.inj ((frame.read newrd).symm.trans rd)
  have eq : u.addr = (tab q).addr := Word.ptr.inj (inc.symm.trans (field.trans six))
  have tag : Scrubbing.tag x tab u.addr = some false := eq.symm ▸ tag_incident live log mq
  refine ⟨?_,old_safe live log mq rfl rfl rfl
    (clip.lane sp part live.graph (loc_key mq) rd) (field.trans six)⟩
  refine ⟨⟨_,clip.lane sp part live.graph (cache_key mq) cache,ptr⟩,
    u,⟨_,clip.lane sp part live.graph (loc_key mq) rd,inc,cut⟩,clip.keep sp part ?_ ?_ rec_⟩
  · intro e;rw [e,root_tag live log] at tag;contradiction
  rw [eq];exact incident_off live log mq

theorem marked_live {q : Loc}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (part : Split z.heap g (retained x a ∪ (saved ∪ f)))
    (clip : Clipped r x b gone t z core g)
    (m : q ∈ remaining x a.pivot) : Live z.heap q := by
  exact (marked_safe st post sp part clip m).1

theorem marked_indices
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (frame : MarkedFrame x a lo hi r t tab core)
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (part : Split z.heap g (retained x a ∪ (saved ∪ f)))
    (clip : Clipped r x b gone t z core g) : Indices x b false a r gone z g := by
  obtain ⟨_,_,_,_,_,_,_,live,log,_⟩ := st.history
  have ext (ys) : exterior z ys = exterior t ys := by
    simp [exterior,keep_selected (s:=z) (v:=t) (fun i _ => clip.regs i)]
  constructor
  · intro d
    rw [scrub_eq clip.regs]
    by_cases eq : d = b
    · rw [retainedCuts,ite_eq_left eq,eq];exact clip.survivors
    rw [retainedCuts,ite_eq_right eq,show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
    exact clip.opposite
  · intro d c m
    rw [scrub_eq clip.regs,ext]
    obtain ⟨_,_,_,hits⟩ := frame.indices.shortcut _ _ (retained_mem.mp m).1
    exact hits
  refine ⟨tab,?_⟩
  intro d q mq stays
  obtain ⟨u,eq,rd,origin,hits⟩ := frame.indices.incident _ _ mq stays
  have mark : Scrubbing.tag x tab u.addr = some false := by
    rw [eq];exact tag_incident live log (inAll mq)
  rw [ext,ext]
  refine ⟨u,eq,clip.keep sp part ?_ ?_ (sp.read rd),origin,hits⟩
  · intro e;rw [e,root_tag live log] at mark;contradiction
  rw [eq];exact incident_off live log (inAll mq)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
