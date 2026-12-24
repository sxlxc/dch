module

public import DCH.Merger.Machine.ReplaceMarkerTrace

/-! Lift a depot run without choosing a second repair. In the contact case the linked updates use the very repair whose bridge stream is reclaimed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


variable {book now : Spine.PinTables}


variable {ids next : Spine.Markers} {cache fresh : Spine.Cache}

inductive Both (I : Inputs) (d : Bool) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    (csp : ℕ) (g : ReversePatch.Links.Store) (book : Spine.PinTables) (ids : Spine.Markers) (cache : Spine.Cache) :
    {X : Finset Point} → Depot I d X → {Y : Inputs} → CallResult (Depot Y d X) → ReversePatch.Links.Store → Spine.PinTables → Spine.Markers → Spine.Cache → ℕ → Prop
  | keep {X : Finset Point} {w : Depot I d X} (same : (w.cabinet.test handle L).ret=true) :
      Both I d handle L reuse csp g book ids cache w
        (finalResult (w.cabinet.keepResult handle L) w.fields [] []) g book ids cache 0
  | contact {p lo hi : Point} {f : Cabinet I d (I.side (!d)).toFinset} {i : FieldsAt}
      {lost issued h now next fresh time} (t : Cabinet.Trace f p L)
      (pivot : f.readAt handle=some p) (diff : (f.test handle L).ret=false)
      (install : (Metered.entry f.image.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState f.image.heap d) handle L reuse)
      (pass : t.Runs handle lo hi reuse csp) (reclaim : Captured t lost issued)
      (update : t.repair.UpdateMarkers lo hi f.arc.edge t.tags f.store f.fixed t.sweep book now g h ids next cache fresh time) :
      Both I d handle L reuse csp g book ids cache ⟨f,i⟩
        (finalResult (f.installed handle L reuse t.result) i lost issued) h now next fresh time
  | blank {p lo hi : Point} {f : Cabinet I d (I.side (!d)).toFinset} {i : FieldsAt}
      (t : Cabinet.BlankTrace f p L lo hi)
      (pivot : f.readAt handle=some p) (diff : (f.test handle L).ret=false)
      (install : (Metered.entry f.image.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState f.image.heap d) handle L reuse)
      (pass : t.Runs handle reuse) :
      Both I d handle L reuse csp g book ids cache ⟨f,i⟩
        (finalResult (f.installed handle L reuse t.result) i [] []) g book ids cache 0

theorem Both.base (actual : Both I d handle L reuse csp g book ids cache w b h now next fresh time) :
    Reclaim.Run w handle L reuse csp b := by
  cases actual with
  | keep same => exact .keep same
  | contact t pivot diff install pass log _ =>
    exact .replace pivot diff install (.contact t pass log)
  | blank t pivot diff install pass => exact .replace pivot diff install (.blank t pass)

theorem follow (ok : w.Valid) (held : w.cabinet.arc.threaded g)
    (prior : w.cabinet.arc.anchored book) (seen : w.cabinet.arc.labelled ids)
    (cached : w.cabinet.arc.cached d g cache) (bound : reversible w.cabinet)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    (run : Reclaim.Run w (w.loc.locate p) L reuse csp b)
    (new : Exchange.Ready b.state.cabinet.arc.forward b.state.cabinet.arc.reverse) :
    ∃h now next fresh time,Both I d (w.loc.locate p) L reuse csp g book ids cache w b h now next fresh time ∧
      Posted w.cabinet L csp b h now next fresh time := by
  have start := ok.valid.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  have ready := exchange_ready ok.valid bound
  have space := budget ok.valid gp ex
  cases w with
  | mk f idx =>
    cases run with
    | keep same =>
      refine ⟨g,book,ids,cache,0,.keep same,cached,seen,0,⟨prior,0,⟨held,?_,Nat.zero_le _⟩,Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _,Nat.zero_le _⟩
      change 0+credit f csp≤credit f csp+_
      rw [Nat.zero_add]
      exact Nat.le_add_right _ _
    | @replace q out lost issued pivot diff install pass =>
      have eq : p=q := Option.some.inj (start.symm.trans pivot)
      subst q
      cases pass with
      | contact t actual cap =>
        obtain ⟨h,time,rewrite_,paid⟩ := contact actual ok.valid legal held space
        obtain ⟨now,bill,update,pins,small⟩ :=
          tables actual ok.valid legal held prior bound rewrite_ paid.ok
        obtain ⟨next,fresh,charge,posted,valid,labels,tm,peak⟩ :=
          update.markers actual.forward.checked legal gp ex gp' ex' actual.source held seen actual.joined paid.ok
            cached ready new
        refine ⟨h,now,next,fresh,charge,.contact t pivot diff install actual cap posted,valid,labels,bill,
          ⟨pins,time,⟨paid.ok,paid.cost,paid.space⟩,?_⟩,?_⟩
        · have ⟨one,two⟩ := draw_cost t
          simp only [finalResult,Cabinet.installed]
          constructor <;> omega
        · have ⟨one,two⟩ := result_charge t
          simp only [finalResult,Cabinet.installed]
          constructor <;> omega
      | blank t actual =>
        exact ⟨g,book,ids,cache,0,.blank t pivot diff install actual,
          Spine.Cached.blank cached ready.geometry.front actual.renewed,blank_labels t seen,0,
          ⟨blank_tables actual prior bound,0,blank actual legal held,Nat.zero_le _,Nat.zero_le _⟩,
          Nat.zero_le _,Nat.zero_le _⟩

end Threaded

end DCH.Merger.Physical.PaperReplace
