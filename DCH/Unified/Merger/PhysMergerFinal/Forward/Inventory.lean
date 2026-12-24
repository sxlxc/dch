module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Transfer
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Advance
import Mathlib.Tactic

/-! Reassemble the rows reserved by successive marked turns. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open Decode

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Contact.Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}

variable {frame : Heap} {new freshE : List Event} {batch ids : List ℕ} {o : Op}
  {os : List Op} {ys : List SiteData}

structure Projection (x : Data) (sd : Bool) (h base frame : Heap)
    (w : Word) (input : Triple) (new : List Event) (ids : List ℕ) (o : Op)
    (pending : List SiteData) : Prop where
  grows : Region frame base (new.flatMap eventRows ++ ids ++ o.spare.toList ++ pending.flatMap SiteData.ids)
  length : 2 * ids.length = 5 * new.length
  clean : ∀ z ∈ pending, Clean frame z
  dividers : ∀ item ∈ new, DividerAt h frame item
  parked : o.parked.toList = pending
  here : o.addr ∈ ids ++ o.spare.toList ++ pending.flatMap SiteData.ids
  row : frame.lookup o.addr = some (o.row w)
  ptr : link input = .ptr o.addr
  aux : o.aux = ids
  live : Op.live x sd frame o

variable {core parent : Heap} {stack : List ℕ} {laterInput : Triple}

theorem Advance.project (step : Advance x sd τ h base W js w events input cost more pending later
    frame new ids o) (old : Region base parent stack) :
    ∃ core, Region frame core stack ∧ Projection x sd h parent core w input new ids o pending := by
  obtain ⟨core,keep,grow⟩ := (step.grows.compose old).move.partition
  have eq : ∀ i ∈ new.flatMap eventRows ++ ids ++ o.spare.toList ++ pending.flatMap SiteData.ids,
      core.lookup i = frame.lookup i :=
    fun i mi => projected keep _ ((grow.domain _).mpr (.inl mi))
  refine ⟨_,keep,grow,step.length,?_,?_,step.parked,step.here,?_,step.ptr,step.aux,?_⟩
  · intro z m
    exact (step.next.2.1 _ m).move (fun i mi =>
      eq _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,mi⟩)))
  · intro item m
    apply (step.dividers _ m).move
    exact eq _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨item,m,by simp [eventRows]⟩))))
  · have := step.here
    apply Eq.trans _ step.row
    apply eq
    simp only [List.mem_append] at this ⊢
    tauto
  apply Op.live_move step.live
  intro i mi
  rw [step.aux] at mi
  exact eq _ (by simp [mi])

theorem Projection.merge (step : Projection x sd h base frame w input new ids o pending) (tail : Inventory x sd h frame (link input) out freshE batch os ys) :
    Inventory x sd h base w out (freshE ++ new) (batch ++ ids) (os ++ [o]) (ys ++ pending) := by
  have sub : ∀ i, i ∈ os.map Op.addr → i ∈ freshE.flatMap eventRows ++ batch ++
      os.filterMap Op.spare ++ ys.flatMap SiteData.ids := by
    intro i m
    have p := tail.subset m
    simp only [List.mem_append] at p ⊢
    tauto
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (tail.rows.compose step.grows).perm
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.flatMap_append,List.filterMap_append,filter_one,List.count_append]
    omega
  · rw [List.length_append,List.length_append]
    have := tail.length
    have := step.length
    omega
  · intro z m
    exact (List.mem_append.mp m).elim (tail.clean _) (fun mz => (step.clean _ mz).mono tail.rows.keep)
  · intro item m
    exact (List.mem_append.mp m).elim (tail.dividers _) (fun mi => (step.dividers _ mi).mono tail.rows.keep)
  · have r := tail.reads
    rw [step.ptr] at r
    exact r.snoc (tail.rows.keep _ _ step.row)
  · rw [top_snoc,tail.ptr,step.ptr]
  · rw [List.filterMap_append,filter_one,tail.parked,step.parked]
  · rw [List.map_append,List.map_singleton]
    refine List.nodup_append.mpr ⟨tail.unique,by simp,?_⟩
    intro i m j n eq
    obtain rfl := List.mem_singleton.mp n
    subst i
    exact tail.rows.free _ (sub _ m) (Finmap.mem_of_lookup_eq_some step.row)
  · refine ⟨by simp [List.flatMap_append,tail.twins.1,step.aux],?_⟩
    intro a m
    rcases List.mem_append.mp m with m|m
    · exact tail.twins.2 _ m
    obtain rfl := List.mem_singleton.mp m
    apply Op.live_move step.live
    intro i hi
    rw [step.aux] at hi
    apply Eq.symm
    apply projected tail.rows
    exact (step.grows.domain _).mpr (.inl (by simp [hi]))
  intro i m
  rw [List.map_append,List.map_singleton] at m
  rw [List.filterMap_append,filter_one,List.flatMap_append]
  rcases List.mem_append.mp m with m|m
  · have p := tail.subset m
    simp only [List.mem_append] at p ⊢
    tauto
  obtain rfl := List.mem_singleton.mp m
  have p := step.here
  simp only [List.mem_append] at p ⊢
  tauto

open SplitterFast (fastSplitter)

theorem Advance.capacity {m : ℕ} (step : Advance x sd τ h base W js w events input cost more pending later
    frame new ids o) (room : Space m more (pending ++ []))
    (cap : peak base m + 10 * probes js + 10 ≤ limit) (lt : probes more < probes js) :
    Space (occupancy more []) more [] ∧ peak frame (occupancy more []) + 10 * probes more + 11 ≤ limit := by
  rw [List.append_nil] at room
  obtain ⟨bound,storage⟩ := room
  have size := step.grows.cardinality
  rw [List.length_append] at size
  have extra := step.limit
  have retired := archiveSize (ss:=pending) fun z mz =>
    (storage_closed (step.next.2.1 z mz).suspended.2).ids
  have limit' : occupancy more [] + DisjointCore.slots pending ≤ m := by
    simp only [occupancy,DisjointCore.slots,List.length_append,List.map_append,List.sum_append,
      List.append_nil] at bound ⊢
    omega
  have total := Nat.mul_le_mul_left (6+fastSplitter.C) limit'
  rw [Nat.mul_add] at total
  have tree := Nat.mul_le_mul_left fastSplitter.C ((Nat.le_add_right _ _).trans limit')
  refine ⟨⟨le_rfl,storage⟩,?_⟩
  unfold peak at cap ⊢
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
