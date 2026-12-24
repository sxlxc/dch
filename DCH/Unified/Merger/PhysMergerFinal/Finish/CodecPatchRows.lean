module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTracks
import Mathlib.Tactic

/-! A temporary bridge index changes only node rows. Extend the logical compressed witness to the full search heap. -/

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
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {patched : Heap} {jump : Bypasses}
def Rest (y : Data) (h g : Heap) : Prop :=
  ∀ i, DisjointCoreBack.Away y i → ∀ row, h.lookup i = some row → g.lookup i = some row

theorem Guard.off (guard : Guard y h J G)
    (mv : v ∈ y.lane d) : DisjointCoreBack.Away y v.addr := by
  intro _ hit
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,ys,cut⟩ := List.append_of_mem mu
  obtain ⟨_,_,_,_,row⟩ := TaggedLane.read (guard.1 _) cut
  obtain ⟨_,lk,val⟩ := guard.2.1 _ _ mv
  rw [←eq,row] at lk
  cases Option.some.inj lk
  change TaggedLane.after ys = TieBookWrapper.bit d at val
  unfold TaggedLane.after optPtr at val
  split at val <;> simp [TieBookWrapper.bit] at val

private theorem restoreMap (is : Finset ℕ) (row : ℕ → Row) :
    ∃ h : Heap, ∀ i, h.lookup i = if i ∈ is then some (row i) else none := by
  induction is using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert j is _ ih =>
    obtain ⟨h,look⟩ := ih
    refine ⟨h.insert j (row j),fun i => ?_⟩
    by_cases eq : i = j
    · subst i;simp
    simp [Finmap.lookup_insert_of_ne _ eq,look,eq]

theorem logical_patch (guard : Guard y h J G) (mask : Compressed y q h)
    (rows : ∀ d, FullLanes q d (y.lane d)) (rest : Rest y h patched) :
    ∃ t, Compressed y t patched ∧ Rest y q t := by
  let r (i) := if Deep y i then (q.lookup i).getD (fun _ => .nil)
    else (patched.lookup i).getD (fun _ => .nil)
  obtain ⟨t,look⟩ := restoreMap patched.keys r
  have read {i : ℕ} (m : Deep y i) : DisjointCoreBack.Away y i ∧ ∃ row, q.lookup i = some row := by
    obtain ⟨v,mv,rfl,_⟩ := m.loc
    obtain ⟨d,md⟩ : ∃ d, v ∈ y.lane d :=
      (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    refine ⟨guard.off md,?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp md
    obtain ⟨_,_,⟨_,lk,_⟩,_⟩ := (rows d).cells _ hi
    exact ⟨_,lk⟩
  refine ⟨t,⟨fun i => ?_⟩,?_⟩
  · rw [look]
    split
    next m =>
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
      by_cases deep : Deep y i
      · obtain ⟨off,_,rd⟩ := read deep
        have eq := rest i off _ (mask.read rd)
        simp [r,eq,deep,rd]
      simp [r,lk,deep,compress_keep deep]
    next m => exact Finmap.lookup_eq_none.mpr (fun n => m (Finmap.mem_keys.mpr n))
  intro i off row rd
  have lk := rest i off _ (mask.read rd)
  rw [look,ite_eq_left (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))]
  by_cases deep : Deep y i
  · simp [r,deep,rd]
  simp [r,deep,lk,compress_keep deep]

theorem patch_rows (guard : Guard y h J G)
    (tag : ∀ d, Tagged q (y.lane d) (y.jump d))
    (rows : ∀ d, FullLanes q d (y.lane d)) (rest : Rest y q patched) :
    ∀ d, FullLanes patched d (y.lane d) := by
  intro d
  refine ⟨(rows d).unique,?_⟩
  intro i hi
  obtain ⟨side,virt,⟨_,rd,fields⟩,r,lk,old,link⟩ := (rows d).cells i hi
  have mv := List.getElem_mem (l:=y.lane d) hi
  refine ⟨side,virt,⟨_,rest _ (guard.off mv) _ rd,fields⟩,r,rest _ ?_ _ lk,old,link⟩
  intro d' hit
  obtain ⟨v,m,eq⟩ := List.mem_map.mp hit
  obtain ⟨l,u,cut⟩ := List.append_of_mem m
  obtain ⟨_,b,_,jump_,node⟩ := TaggedLane.read (tag d') cut
  rw [←eq,node] at lk
  cases Option.some.inj lk
  change b = .ptr (y.lane d)[i].addr at link
  rcases jump_ with nil|⟨s,ms,ptr⟩
  · rw [nil] at link;contradiction
  have m' : s ∈ y.lane d' := by rw [cut];simp [ms]
  exact guard.off mv d' (List.mem_map.mpr ⟨s,m',Word.ptr.inj (ptr.symm.trans link)⟩)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
