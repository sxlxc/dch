module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Collect
import Mathlib.Tactic

/-! Insert the immutable tree beside the protected rows, and project
the inventory back to the original heap after release. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}

variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {out : Triple} {after_ cost : ℕ}
  {q : PayloadQuery j.state j.a j.d} {pending : List SiteData} {later : List Event} {input : Triple}

open TieBookWrapper (Split)
open Decode (Op Inventory Reads)

theorem putIndex (init : ScanFrame base u js [] events)
    (active : PresentJobs x sd τ h (primaryState u) js)
    (sp : Split g o u.heap) :
    ScanFrame (o ∪ base) (replace u g) js [] events ∧
    PresentJobs x sd τ h (primaryState (replace u g)) js ∧ o.Disjoint base := by
  obtain ⟨cells,part,keys⟩ := init.region.split
  have old := sp
  rw [part.eq] at sp
  obtain ⟨reg,off⟩ := sp.swap part.sep
  have rows : Region g (o ∪ base) (footprint js []) :=
    Region.of_split reg keys init.region.unique
  refine ⟨(scan_transfer (u:=u) (v:=replace u g) rfl rows ?_ init active
    (init.2.2.mono (fun _ _ lk => TieBookWrapper.rightRead off lk))).1,
    (scan_transfer (u:=u) (v:=replace u g) rfl rows ?_ init active
    (init.2.2.mono (fun _ _ lk => TieBookWrapper.rightRead off lk))).2,off⟩
  all_goals
    intro i mi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((init.region.domain _).mpr (.inl mi))
    exact ((swapSplit old).read rd).trans rd.symm

theorem reads_move {os : List Op} (rd : Reads g w os)
    (eq : ∀ i ∈ os.map Op.addr, h.lookup i = g.lookup i) : Reads h w os := by
  induction os with
  | nil => trivial
  | cons a os ih =>
    exact ⟨(eq _ List.mem_cons_self).trans rd.1,ih rd.2 (fun _ m => eq _ (.tail _ m))⟩

variable {ys : List SiteData} {os : List Op} {fresh : List Event}
theorem removeIndex (inv : Inventory x sd h (o ∪ base) w u fresh ids os ys)
    (prior : Contact.Log base events) (lg : Contact.Log u.heap (fresh ++ events))
    (sep : o.Disjoint base) :
    ∃ g, Split u.heap o g ∧ Inventory x sd h base w (replace u g) fresh ids os ys ∧
      Contact.Log g (fresh ++ events) := by
  obtain ⟨cells,part,keys⟩ := inv.rows.split
  obtain ⟨sp,off⟩ := part.swap sep
  let g := cells ∪ base
  let names := fresh.flatMap eventRows ++ ids ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids
  have rows : Region g base names := Region.of_split ⟨rfl,off⟩ keys inv.rows.unique
  have keep (i) (m : i ∈ names) : g.lookup i = u.heap.lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((rows.domain _).mpr (.inl m))
    exact rd.trans ((swapSplit sp).read rd).symm
  have divs : ∀ e ∈ fresh, DividerAt h g e := by
    intro e me
    apply (inv.dividers _ me).move
    exact keep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨e,me,by simp [eventRows]⟩))))
  refine ⟨_,sp,⟨rows,inv.length,?_,divs,?_,inv.ptr,inv.parked,inv.unique,inv.twins.move ?_,inv.subset⟩,?_⟩
  · intro a ma
    exact (inv.clean _ ma).move (fun _ m => keep _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ma,m⟩)))
  · apply reads_move inv.reads
    intro i m
    apply keep
    have := inv.subset m
    simp only [names,List.mem_append] at this ⊢
    tauto
  · intro i mi
    exact keep _ (by simp [names,mi])
  have old := prior.mono rows.keep
  refine ⟨lg.unique,?_,?_,lg.links⟩
  · intro e me
    rcases List.mem_append.mp me with m|m
    · exact (keep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨e,m,by simp [eventRows]⟩))))).trans (lg.live _ me)
    exact old.live _ m
  intro e me
  rcases List.mem_append.mp me with m|m
  · obtain ⟨_,_,_,eq,lk⟩ := divs _ m
    exact ⟨_,eq,Finmap.mem_of_lookup_eq_some lk⟩
  exact old.dividers _ m

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
