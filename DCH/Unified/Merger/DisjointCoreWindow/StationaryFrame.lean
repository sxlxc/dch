module
public import DCH.Unified.Merger.DisjointCoreWindow.FenceFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue CutList DisjointCoreTwoPhase SearchBounds Filter
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem worklist {g h : Heap} (part : Split h g f) (rows : WindowQueue.Rows g zs) :
    Worklist h zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,q,row,low,high⟩,tail⟩ := rows
    exact ⟨⟨p,q,.nil,.nil,.nil,.nil,part.read row,part.read low,part.read high⟩,ih tail⟩

structure Waiting (s : DisjointCoreTwoPhase.State) (d : WindowData) (J : Inputs)
    (G : Finset Point) (old : ℕ) : Prop extends Spliced d J G old where
  exterior : ArchivePath.Chains s.heap (fun j => (d.exteriorSites j).map SiteData.addr)
  tape : CertRefine.Seed.Contains d.directory s.heap
  directory : saved s (cell 33) = d.head
  rows : Worklist s.heap d.windowSites
  head : s.reg (port 0) = front (d.windowSites.map SiteData.addr)
  initial : saved s (arg 3) = .nil
  zero : saved s (arg 9) = .nil
  retired_nil : saved s retiredSlot = .nil
  jobs_nil : saved s (cell 25) = .nil
  retained_nil : saved s (cell 31) = .nil
  forward_nil : saved s (cell 24) = .nil
  previous_nil : saved s (arg 2) = .nil
  emit_blank : ∀ i : Fin 10, i.val < 3 → saved s (Emit.source i) = .nil
  events_nil : saved s (Emit.source 3) = .nil
  flags : ∀ z ∈ d.windowSites, saved s (arg 1) = {z with closed := true}.flags ∧
    saved s (arg 4) = {z with closed := false}.flags
  distinct : (d.windowSites.flatMap SiteData.ids).Nodup
  tape_off : ∀ i ∈ d.windowSites.flatMap SiteData.ids, i ∉ d.directory
  chains : ∀ᶠ τ in levels, ∀ j, ChainAt (d.lane j) τ ((painted τ J G).side j).toFinset

theorem Stationary.waiting (st : Stationary x data r b a lo hi zs f v s t)
    (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ d : WindowData, d.lane = data.lane ∧ d.exteriorSites = data.archive ∧
      d.windowSites = side zs (!b) ∧
      Waiting (phaseView t) d J G (x.reserve - archiveReserve (side zs b)) ∧
      d.head = t.reg (Handoff.cell 33) ∧
      (∃ k, Split t.heap k (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
        ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr)) ∧
      ∃ br : SearchBracket d, Full br ∧ br.Stored t.heap ∧ br.fence.cut t.heap = t.heap := by
  obtain ⟨_,k,dir,_,part,sep,_,_,act,rows,live,_,paths,_,es,_,_,_,tape,_⟩ := st.frame
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  let d : WindowData := ⟨data.lane,data.archive,side zs (!b),es,dir,t.reg (Handoff.cell 33)⟩
  have nd : ((side zs (!b)).flatMap SiteData.ids).Nodup := by
    have both := routed_unique graph route
    rw [List.flatMap_append] at both
    cases b
    · exact (List.nodup_append.mp both).2.1
    exact (List.nodup_append.mp both).1
  have plain (z) (m : z ∈ side zs (!b)) : z.owner = none ∧ ClosedSite x k z := by
    refine ⟨?_,live z m⟩
    obtain ⟨y,my,_,rfl⟩ := mem_side.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (route.order.subset my)
    rfl
  obtain ⟨store,frag,_⟩ := queue_fragment rows nd plain
  have init := act.ready
  have port0 : (phaseView t).reg (port 0) = t.reg (win 0) := by
    change (if h : 0 < R_win then t.reg ⟨0,h⟩ else .nil) = _
    exact dite_eq_left (win 0).isLt
  have src : ∀ j, (d.lane j).map Loc.point = source J G j := fun j => (st.paths out j).1
  have exterior : ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr) := by
    change ArchivePath.Chains k (fun j => (data.archive j).map SiteData.addr)
    simp only [out.routed.archives]
    exact paths
  refine ⟨d,rfl,rfl,rfl,⟨⟨src,tape,st.small,?_⟩,
    ?_,fun _ _ lk => (part.swap sep).1.read lk,read _ _,worklist part rows,port0.trans st.current,
    (read t 3).trans init.initial,(read t 9).trans init.zero,(read t 29).trans init.retired,
    (read t 25).trans init.jobs,(read t 31).trans init.retained,(read t 24).trans init.forward,
    (read t 2).trans init.previous,?_,(read t 13).trans init.events,?_,nd,?_,?_⟩,rfl,⟨k,part,sep,exterior⟩,
    SearchBounds.full src (fun j => (st.paths out j).2.1)⟩
  · rw [← st.balance,Nat.add_sub_cancel];rfl
  · exact ⟨fun j =>
      ⟨(exterior.path j).1.move fun _ _ _ lk => ⟨_,part.read lk,rfl⟩,
       (exterior.path j).2.move fun _ _ _ lk => ⟨_,part.read lk,rfl⟩⟩,exterior.unique⟩
  · intro i lt
    have eq : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases eq with rfl|rfl|rfl
    · exact (read t 10).trans init.emit.1
    · exact (read t 11).trans init.emit.2.1
    exact (read t 12).trans init.emit.2.2
  · intro z m
    have flags := act.allFlags z (by rw [side_twice,ite_eq_left rfl];exact m)
    exact ⟨(read t 1).trans flags.1,(read t 4).trans flags.2⟩
  · intro i m
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp ((frag.mem _).mpr m)
    exact (rows_disjoint_union_right.mp part.sep).1 i (Finmap.mem_of_lookup_eq_some (frag.read _ _ lk))
  filter_upwards [out.routed.exact,TieBookWrapper.padded edit.pivot.2.2.2 G] with τ geo pad
  exact fun j => ⟨(geo j).2.1.trans (pad.legal.side_canonical j),congrArg List.toFinset (geo j).2.1⟩

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
