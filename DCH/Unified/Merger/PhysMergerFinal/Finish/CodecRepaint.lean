module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOriginPins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPermutation
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseAssignment
import Mathlib.Tactic

/-! Pins on the edited hidden strand remain valid through the bridge and hull writes. -/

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


theorem applied_pin (o : Option Refit) {word : Word}
    (m : Hull.Field h i 8 word) : Hull.Field (Applied h o) i 8 word := by
  cases o with
  | none => exact m
  | some z =>
    unfold Applied Refit.retie
    repeat' first | exact m | apply Hull.Field.keep _ (Or.inr (by decide))

include w
theorem Repaired.enabled (v : Loc) (active : Enabled x v) : Enabled y v := by
  rcases active with m|⟨u,pair,ne⟩
  · exact .inl m
  refine .inr ⟨u,?_,ne⟩
  obtain ⟨pre,tail,before,after⟩ := w.prepared.model.span
  by_cases side : v.side = b
  · rw [side,before] at pair
    rw [side,after]
    rcases splice_pair vs pair with pair|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair
    · exact (ne w.prepared.inside.buried.left).elim
    exact (ne w.prepared.inside.buried.right.symm).elim
  have opp : v.side = !b := by cases b <;> cases e : v.side <;> first | rfl | exact (side e).elim
  rwa [opp,w.prepared.model.other,←opp]

theorem Repaired.qpin (mask : Compressed y q (dressed ll rr done_))
    (m : v ∈ y.lane d) :
    ∃ row, q.lookup v.cache = some row ∧ (row 8 = .nil ∨ v ∈ x.lane d ∧
      ∃ r, h.lookup v.cache = some r ∧ row 8 = r 8) := by
  obtain ⟨_,z,_⟩ := w.prior
  obtain ⟨old,_,_,_,phase,lane,_⟩ := z.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,packed,bl,_⟩ := phase.prior
  have oldMem : v ∈ old.lane d := by rw [←lane];exact m
  obtain ⟨r,rd,origin⟩ := link.cacheSource oldMem
  have pin : Hull.Field done_ v.cache 8 (r 8) :=
    ⟨_,(link.unwritten oldMem bl).2.trans (packed.read rd),compress_other (by decide)⟩
  obtain ⟨_,lk,same⟩ := applied_pin rr (applied_pin ll pin)
  obtain ⟨t,get⟩ := Finmap.mem_iff.mp (mask.mem.mp (Finmap.mem_of_lookup_eq_some lk))
  cases Option.some.inj (lk.symm.trans (mask.read get))
  have eq : t 8 = r 8 := (compress_other (by decide)).symm.trans same
  refine ⟨_,get,?_⟩
  exact origin.imp (eq.trans ·) fun p => ⟨p.1,_,p.2,eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
