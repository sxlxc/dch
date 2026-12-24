module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontAudit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.GeometricInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Overlay DisjointCoreTwoPhase Phase Filter

def ArchivedKind (d : BoundRec) := d.kind = .equality ∨ d.kind = .established

private theorem kind_of_match {S T : Finset Point} {H : Finset Shortcut} {e : SiteEnd S T H}
    {τ : Params} {d : BoundRec} {high : Bool} (matchesEnd : d.matches τ high e) :
    ArchivedKind d := by
  cases e with
  | selected => exact .inr matchesEnd.1
  | equality => exact .inl matchesEnd.1

private theorem of_plain {S V : Finset Point} {H : Finset Shortcut} {τ : Params}
    {tab : CandidateTable S} {rs : List (Exchange.Record tab V H)} {ss : List SiteData}
    {z : SiteData} (rows : List.Forall₂ (History.Corresponds τ) rs ss) (hit : z ∈ ss) :
    ArchivedKind z.lo ∧ ArchivedKind z.hi := by
  induction rows with
  | nil => contradiction
  | cons hd _ ih =>
    rcases List.mem_cons.mp hit with rfl|mem
    · exact ⟨kind_of_match hd.low,kind_of_match hd.high⟩
    exact ih mem

private theorem mark_subset {ss : List SiteData} {z : SiteData} {d : BoundRec}
    (k : ArchivedKind d) (hit : z ∈ ss) (face : d ∈ [z.lo,z.hi]) : marks d ⊆ selectedSites ss := by
  intro p mp
  have ne : d.kind ≠ .awaiting := by rcases k with h|h <;> simp [h]
  unfold marks at mp
  split at mp
  next h =>
    have established := h.1.resolve_right ne
    obtain rfl := Finset.mem_singleton.mp mp
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d,List.mem_flatMap.mpr ⟨z,hit,face⟩,
      ite_eq_left ⟨established,h.2⟩⟩)
  contradiction

private theorem from_mark {ys : List SiteData} {p : Point} (hit : p ∈ origins ys) :
    ∃ z ∈ ys, p ∈ marks z.lo ∨ p ∈ marks z.hi := by
  induction ys with
  | nil => simp [origins] at hit
  | cons z ys ih =>
    rw [origins,Finset.mem_union,Finset.mem_union] at hit
    rcases hit with one|tail
    · exact ⟨z,.head _,one⟩
    obtain ⟨_,mem,found⟩ := ih tail
    exact ⟨_,.tail _ mem,found⟩

open Opening SideQueue CutList RetireQueue
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.kinds {z : SiteData} (hit : z ∈ ys) : ArchivedKind z.lo ∧ ArchivedKind z.hi := by
  obtain ⟨y,my,_,_,_,_,ch,_⟩ := out.batch.source hit
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.edit.routed.result
  obtain ⟨src,mem,pol,rfl⟩ := mem_side.mp my
  obtain ⟨old,mold,rfl⟩ := List.mem_map.mp (route.order.subset mem)
  obtain ⟨_,logic⟩ := out.edit.edit.edit.history.1
  obtain ⟨τ,cert,⟨pair⟩⟩ := (logic.cert.and (History.from_logical logic b)).exists
  have orig : old ∈ x.archive (!b) := by
    obtain ⟨d,md⟩ : ∃ d, old ∈ x.archive d :=
      (List.mem_append.mp (List.mem_filter.mp mold).1).elim
        (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    have eq : d = !b := ((cert.directions d).polarity old md).symm.trans pol
    exact eq ▸ md
  rw [ch.bounds.1,ch.bounds.2]
  change ArchivedKind old.lo ∧ ArchivedKind old.hi
  cases eq : old.owner with
  | none => exact of_plain pair.ordinary (List.mem_filter.mpr ⟨Data.mem_serial.mpr orig,by simp [eq]⟩)
  | some o =>
    obtain ⟨_,_,_,_,_,_,_,west,east,_⟩ := (cert.directions (!b)).crossings old orig o eq
    exact ⟨kind_of_match west,kind_of_match east⟩

theorem Scanned.marks : Phase.origins ys ⊆ selectedSites (side zs (!b)) := by
  intro pt mp
  obtain ⟨z,hit,loc⟩ := from_mark mp
  obtain ⟨y,my,_,_,_,_,ch,_⟩ := out.batch.source hit
  have kinds := out.kinds hit
  rcases loc with left|right
  · exact mark_subset kinds.1 my (by rw [ch.bounds.1];simp) left
  exact mark_subset kinds.2 my (by rw [ch.bounds.2];simp) right

theorem Scanned.noWalk {z : SiteData} (hit : z ∈ ys) (d : Bool) :
    Dispatch.action z ≠ .walk d := by
  obtain ⟨lo|lo,hi|hi⟩ := out.kinds hit <;>
    norm_num [Dispatch.action,Dispatch.choose,lo,hi,Kind.code] <;> split <;> simp

end DCH.Unified.Merger.DisjointCoreWindow
