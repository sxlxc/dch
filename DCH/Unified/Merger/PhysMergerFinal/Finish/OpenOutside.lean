module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTiles
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryWings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

open SpineFront ArchivePath TaggedLane Extract Crossing
open DisjointCoreCreate hiding addresses ids
namespace Outlook
open EnclosedSpan
variable {us vs left right : List SiteData} {l r : Bool} {stock : Bool → List SiteData}



/-- A left or right open face adds the last or first pair of ordinary sites to
the repair.  Retained crossing records never belong to those pairs. -/
structure Expanded (job : Work root I J K G u b flip p xs h f src out)
    (stock : Bool → List SiteData) (us left right vs : List SiteData) (l r : Bool) : Prop where
  cut : spine job.x = (us ++ left) ++ (job.rows.map Prod.snd ++ (right ++ vs))
  west : ∀ z ∈ left, z.polarity = b
  east : ∀ z ∈ right, z.polarity = b
  low : left.length = 2 * l.toNat
  high : right.length = 2 * r.toNat
  rows : ∀ d, stock d = (job.data.archive d).filter fun z =>
    decide (z.addr ∉ (left ++ right).map SiteData.addr)

variable (cut : Expanded job stock us left right vs l r)

include cut

theorem Expanded.outside (d : Bool) :
    (side us d ++ side vs d).Perm (Archive.ordinary (stock d)) := by
  obtain ⟨_,_,_,_,live,_,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [addresses,cut.cut,List.map_append] at nd
  have free : ((us ++ ((left ++ right) ++ vs)).map SiteData.addr).Nodup := by
    have sub := (List.sublist_append_right ((job.rows.map Prod.snd).map SiteData.addr)
      ((right ++ vs).map SiteData.addr)).append_left ((us ++ left).map SiteData.addr)
    simp only [List.map_append] at nd sub
    simpa only [List.map_append,List.append_assoc] using nd.sublist sub
  let off := fun z : SiteData => decide (z.addr ∉ (left ++ right).map SiteData.addr)
  have same : (side (us ++ left) d ++ side (right ++ vs) d).filter off =
      side us d ++ side vs d := by
    unfold side
    rw [←List.filter_append,List.append_assoc us left,←List.append_assoc left right vs,
      List.filter_filter]
    conv_lhs =>
      arg 1
      ext z
      exact Bool.and_comm ..
    rw [←List.filter_filter]
    change ((us ++ ((left ++ right) ++ vs)).filter (fun z =>
      decide (z.addr ∉ (left ++ right).map SiteData.addr))).filter _ = _
    rw [without free,List.filter_append]
  rw [←same]
  refine ((Outlook.outside cut.cut d).filter off).trans (List.Perm.of_eq ?_)
  rw [cut.rows,Archive.ordinary,Archive.ordinary,List.filter_filter,List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm ..)

theorem Expanded.owner {d : Bool} {z : SiteData}
    (mem : z ∈ job.data.archive d) (hit : z.owner ≠ none) :
    z ∈ stock d := by
  rw [cut.rows]
  refine List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩
  intro m
  obtain ⟨y,my,e⟩ := List.mem_map.mp m
  have occurs : y ∈ spine job.x := by
    rw [cut.cut]
    simp only [List.mem_append] at my ⊢
    exact my.elim (fun l => .inl (.inr l)) (fun r => .inr (.inr (.inl r)))
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  have plain : y ∈ History.plain job.x y.polarity := by
    rw [←ov.streams]
    exact List.mem_filter.mpr ⟨occurs,by simp⟩
  obtain ⟨key,blank⟩ := List.mem_filter.mp plain
  have unique := ArchivePath.unique live.graph
  rw [both_eq] at unique
  have both {d} {w : SiteData} (m : w ∈ job.x.archive d) : w ∈ job.x.both := by
    cases d <;> simp [Data.both,m]
  have same := List.inj_on_of_nodup_map unique (both (Data.mem_serial.mp key))
    (both (ArchiveNames.old_site mem).1) e
  exact hit (same ▸ Option.isNone_iff_eq_none.mp blank)

theorem Expanded.owners (d : Bool) :
    (stock d).filterMap SiteData.owner = (job.data.archive d).filterMap SiteData.owner := by
  let ok := fun z : SiteData => decide (z.addr ∉ (left ++ right).map SiteData.addr)
  have mem : ∀ z ∈ job.data.archive d, z.owner ≠ none → ok z = true := by
    intro z mz marked
    have kept := cut.owner mz marked
    rw [cut.rows] at kept
    exact (List.mem_filter.mp kept).2
  rw [cut.rows]
  change ((job.data.archive d).filter ok).filterMap SiteData.owner = _
  generalize job.data.archive d = ys at mem ⊢
  induction ys with
  | nil => rfl
  | cons z ys ih =>
    have tail := ih (fun _ m => mem _ (.tail _ m))
    by_cases yes : ok z = true
    · cases e : z.owner <;> simp [yes,e,tail]
    have blank : z.owner = none := by
      by_contra no
      exact yes (mem _ List.mem_cons_self no)
    simp [yes,tail,blank]

theorem Expanded.low_side :
    previous l (side (us ++ left) b) = side us b ∧
    side (us ++ left) (!b) = side us (!b) := by
  have dl : side left b = left := List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (cut.west _ m)
  have dn : side left (!b) = [] :=
    List.filter_eq_nil_iff.mpr fun _ m => by simp [cut.west _ m]
  have split (d) : side (us ++ left) d = side us d ++ side left d := by rw [side,List.filter_append];rfl
  rw [split,split (!b),dl,dn,List.append_nil,EnclosedSpan.previous,List.length_append,←cut.low,
    Nat.add_sub_cancel,List.take_left]
  exact ⟨rfl,rfl⟩

theorem Expanded.high_side :
    following r (side (right ++ vs) b) = side vs b ∧
    side (right ++ vs) (!b) = side vs (!b) := by
  have dl : side right b = right := List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (cut.east _ m)
  have dn : side right (!b) = [] :=
    List.filter_eq_nil_iff.mpr fun _ m => by simp [cut.east _ m]
  have split (d) : side (right ++ vs) d = side right d ++ side vs d := by rw [side,List.filter_append];rfl
  rw [split,split (!b),dl,dn,List.nil_append,following,←cut.high,List.drop_left]
  exact ⟨rfl,rfl⟩

end Outlook
end DCH.Unified.Merger.PhysMergerFinal.Finish
