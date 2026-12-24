module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTraced
import Mathlib.Tactic

/-! Physical line, bound and splitter pointers remain meaningful after an interior splice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

variable {e : BoundRec} {line : Line}
theorem joined_site (site : z ∈ x.archive d) : z ∈ x.both := by
  cases d
  · exact List.mem_append_left _ site
  exact List.mem_append_right _ site

theorem all_cuts (m : c ∈ x.cuts d) : c ∈ x.cuts false ++ x.cuts true := by
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem revised_site (site : z ∈ x.archive d) :
    revise ll rr z ∈ (candidate x y ll rr stream).archive d := List.mem_map_of_mem site


theorem exit_records (cuts : y.cuts = x.cuts) (live : LiveGraph x root base outer tab₀)
    (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (clean : Boundaries (Codec.candidate x y ll rr stream))
    (site : z ∈ x.archive d) (ends : e ∈ [z.lo,z.hi]) (ml : line ∈ e.line)
    (kind : e.kind = .equality ∨ (e.kind = .established ∧ ∃ v ∈ line.hitA, True))
    (src : x.hitSource line) :
    y.hitSource line ∧ ∀ v ∈ line.hitB, y.hitPoint v := by
  have mz := revised_site (ll:=ll) (rr:=rr) (stream:=stream) (y:=y) site
  have cls := clean d _ mz e ends
  rcases kind with eq|⟨est,_,left,_⟩
  · obtain ⟨left,right,no⟩ := cls.bare eq _ ml
    simp [Data.hitSource,left,right,no]
  have direction := logic.oriented d _ mz e ends est _ ml
  constructor
  · rcases src with ⟨route,all⟩|⟨c,mc,link,src⟩
    · refine .inl ⟨route,?_⟩
      intro u m
      cases eq : line.hitB with
      | none =>
        rcases cls.terminal est _ ml eq _ m with first|last
        · exact inAll (List.mem_of_mem_head? first)
        exact inAll (List.mem_of_mem_getLast? last)
      | some v =>
        rcases direction u m v eq with ⟨_,pair⟩|⟨c,mc,old,_⟩
        · exact inAll (x:=y) (b:=!d) (Consecutive.mem pair).1
        have pos : c ∈ x.cuts (!d) := by rw [←cuts];exact mc
        subst u
        have off := zone_off live.graph.unique (List.mem_append_left _
          (cut_in pos rfl (show c.left.cache ∈ c.ids by simp [Cut.ids])))
        exact (off.2 (cache_key (all _ m))).elim
    exact .inr ⟨_,by rw [cuts]; exact mc,link,src⟩
  intro v m
  rcases direction _ left _ m with ⟨_,pair⟩|⟨c,mc,_,right⟩
  · exact .inl (inAll (x:=y) (b:=!d) (Consecutive.mem pair).2)
  exact .inr ⟨c,all_cuts (x:=y) (d:=!d) mc,.inr right.symm⟩

include w pro stk
theorem Repaired.site_read (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h) (site : z ∈ x.archive d) (m : i ∈ (unowned z).ids)
    (rd : base.lookup i = some row) :
    (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)).lookup i = some row := by
  have pos : i ∈ siteRows x := List.mem_flatMap.mpr ⟨_,joined_site site,m⟩
  exact w.old_region pro stk live ov (List.mem_append_right _ (in_sites pos))
    (site_not_owner live.graph.unique pos) rd

theorem Repaired.bound_read (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h)
    (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (clean : Boundaries (Codec.candidate x y ll rr stream))
    (site : z ∈ x.archive d) (ends : e ∈ [z.lo,z.hi]) (ok : e.stored x base) :
    e.stored (Codec.candidate x y ll rr stream) (GraphRows.body (Codec.candidate x y ll rr stream)
      (finalHeap win D I J G u' p q)) := by
  obtain ⟨τ,trace,gone⟩ := ((traced logic (revised_site site) (e:=e) ends).and w.absent).exists
  have current (v : Loc) (mv : v ∈ x.all) (mem : v.eval τ ∈ (painted τ J G).points) : v ∈ y.all :=
    w.retain mv (fun eq => gone (eq ▸ mem))
  have both : e = z.lo ∨ e = z.hi := by simpa using ends
  refine ⟨current _ ok.1 trace.1,w.site_read pro stk live ov site ?_ ok.2.1,?_⟩
  · rcases both with rfl|rfl <;> simp [SiteData.ids,unowned]
  intro line ml
  obtain ⟨left,right,rd,src,_⟩ := ok.2.2 _ ml
  obtain ⟨a,b,kind⟩ := trace.2 line ml
  refine ⟨current _ left a,current _ right b,w.site_read pro stk live ov site ?_ rd,
    exit_records w.cuts live logic clean site ends ml kind src⟩
  rcases both with rfl|rfl <;> simp [SiteData.ids,unowned,show _ = some line from ml]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
