module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.EventStack
public import DCH.Unified.Merger.TwoPhaseEngine.MixedInputs
public import DCH.Unified.Merger.TwoPhaseEngine.StageSpace
import Mathlib.Tactic

/-! Recover the physical mixed-queue order from the geometric parcels.
Each current probe starts with the exact occupancy of its singleton queue. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

open Refine (Report Reports PreparedJobs occupancy Space ProbeReady fitsStorage probes)
open Mixed.Sweep (Item checked sites)
variable {S V T : Finset Point} {H : Finset Shortcut}
  {plans : List (Parcel S T H)} {bands : List (SiteBand S V H)}
  {plans₀ : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}

def Parcel.items : Parcel S T H → List (Item S T H)
  | .reverse none .. => []
  | .reverse (some z) .. => [.previous z]
  | .probe j .. => [.stationary j (occupancy [j] [])]

theorem Parcel.sites (plans : List (Parcel S T H)) :
    Mixed.Sweep.sites (plans.flatMap items) = plans.flatMap rows := by
  unfold Mixed.Sweep.sites
  induction plans with
  | nil => rfl
  | cons plan ps ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    cases plan with
    | reverse o _ _ => cases o <;> rfl
    | probe => rfl

theorem Ready.unused (ready : Ready a g τ j) :
    j.z.leftUsed = false ∧ j.z.rightUsed = false := by
  have eq := congrArg Prod.fst ready.payload.flags
  simp only [Handoff.flags,SiteData.flags,Candidate.closedCode,ready.pending.side,
    Word.scalar.injEq,Nat.cast_inj] at eq
  cases hl : j.z.leftUsed <;> cases hr : j.z.rightUsed <;> simp [hl,hr,Bool.toNat] at eq ⊢

theorem reverse_unused (mem : z ∈ stream true w.hist) :
    z.polarity = b ∧ z.leftUsed = false ∧ z.rightUsed = false := by
  obtain ⟨_,ctx,_,_,_,_,_,order,_⟩ := w.ordered.exists
  rw [order.reverse] at mem
  obtain ⟨v,old,rfl⟩ := List.mem_map.mp mem
  exact ⟨(ctx.toSlab.archive old).2.2,rfl,rfl⟩

theorem Ready.storage (ready : Ready a g τ j) : fitsStorage j.z := by
  by_cases cl : j.z.closed = true
  · exact Refine.storage_closed (ready.payload.closed cl)
  obtain ⟨_,_,_,_,rep⟩ := ready.payload.header
  rw [Opening.Represents,ite_eq_right cl] at rep
  obtain ⟨_,tree,_⟩ := rep
  obtain ⟨xs,shape,eq⟩ := tree.unpack
  have len := congrArg List.length eq.1
  simp only [FingerTree24SplitJoin.entries,List.length_map,SiteData.entries,List.length_zip] at len
  exact shape.card_le.trans (Nat.mul_le_mul (show 2 ≤ fastSplitter.C from
    le_trans (by decide : 2 ≤ 1000) SplitterFast.cap_min) (by omega))

theorem Ready.space (ready : Ready a g τ j) :
    Space (occupancy [j] []) [j] [] := by
  refine ⟨le_rfl,?_⟩
  intro k mk
  obtain rfl := List.mem_singleton.mp mk
  exact ready.storage

def Support (w : Work root I J K G u b flip p xs h f src out)
    (τ : Params) (s : State) (plans : List (Packet w τ)) :=
  ∀ j ∈ plans.flatMap Parcel.jobs, ProbeReady w.data (!b) τ w.ext (checked b s j.z) j

theorem Aligned.live (al : Aligned a g τ prior plans₀) :
    ∀ plan ∈ plans₀, plan.Live a g τ := by
  induction al with
  | nil => simp
  | cons head _ ih =>
    intro plan m
    rcases List.mem_cons.mp m with rfl|m
    · exact head.1
    exact ih _ m

theorem Aligned.items (al : Aligned a s.heap τ prior plans₀) (support : Support w τ s plans₀) :
    ∀ item ∈ plans₀.flatMap Parcel.items, Item.ready w.data b τ w.ext s item := by
  intro item m
  obtain ⟨plan,hp,hi⟩ := List.mem_flatMap.mp m
  have live := al.live _ hp
  cases plan with
  | reverse o lo hi =>
    cases o
    · contradiction
    obtain rfl := List.mem_singleton.mp hi
    exact reverse_unused live.1
  | probe j left right =>
    obtain rfl := List.mem_singleton.mp hi
    have ready : Ready a s.heap τ j := live
    have in_ : j ∈ plans₀.flatMap Parcel.jobs := List.mem_flatMap.mpr ⟨_,hp,List.mem_cons_self⟩
    exact ⟨ready.pending.side,ready.unused.1,ready.unused.2,ready.space,
      fun x mx => al.prepared x ((List.mem_singleton.mp mx).symm ▸ in_),support j in_,ready.straddles⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
