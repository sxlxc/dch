module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckRevised
import Mathlib.Tactic

/-! Restoring a shortcut to the graph view removes only its two transient endpoint fields. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Retiring
variable {z t : Cut}

open SpineCore.Init.Ends
open Stationary (Tried Assessed)
open Shorten (Place move installed nearField)
open Outlook (scratch)
variable {e : Bool} {ls rs bank : Tip.Register} {k dst : Heap}

theorem deck_unique (nd : x.bodyIds.Nodup) :
    ((x.cuts false ++ x.cuts true).flatMap Cut.ids).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

theorem deck_eq (nd : x.bodyIds.Nodup) (m : z ∈ x.cuts d) (mi : i ∈ z.ids)
    (n : t ∈ x.cuts e) (ni : i ∈ t.ids) : z = t := by
  have pw : (x.cuts false ++ x.cuts true).Pairwise
      (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
    (List.nodup_flatMap.mp (deck_unique nd)).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
  let sym : Std.Symm (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
    ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
  by_contra ne
  exact List.disjoint_left.mp (pw.forall_of_forall (fun _ _ bad => (bad rfl).elim)
    (Cut.both m) (Cut.both n) ne) mi ni

theorem deck_port (nd : x.bodyIds.Nodup) (m : z ∈ x.cuts d) (mi : i ∈ z.ids) (j : Fin 10) :
    GraphRows.port x i j ↔ i = z.addr ∧ (j = 8 ∨ j = 9) := by
  constructor
  · rintro ⟨p,n,rfl,eq⟩
    obtain ⟨_,away,off,_⟩ := cut_ne_lane nd m mi
    suffices ∀ b phase, p ∈ (SpineCore.jobs x b phase).map phase.patch →
        p.addr = z.addr ∧ (j = 8 ∨ j = 9) by
      simp only [SpineCore.schedule,List.mem_append,List.not_mem_nil,or_false] at n
      rcases n with n|n|n|n|n|n <;> exact this _ _ n
    intro b phase mem
    cases phase with
    | lane =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
      exact (away (List.mem_map_of_mem (inAll (b:=b) mv))).elim
    | cut =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hit
      have same := deck_eq nd m mi (e:=b) mt List.mem_cons_self
      subst t
      exact ⟨rfl,eq⟩
    | site =>
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
      have mem : v ∈ x.both := by cases b <;> simp [Data.both,mv]
      exfalso
      apply off
      refine List.mem_flatMap.mpr ⟨v,mem,?_⟩
      cases e : v.owner <;> simp [siteEntry,Phase.patch,SiteData.ids,e]
  rintro ⟨rfl,eq⟩
  have hit : Phase.cut.patch (cutEntry z) ∈ (SpineCore.jobs x d .cut).map Phase.cut.patch :=
    List.mem_map_of_mem (List.mem_map_of_mem m)
  refine ⟨Phase.cut.patch (cutEntry z),?_,rfl,eq⟩
  cases d <;> simp only [SpineCore.schedule,List.mem_append] <;> tauto

theorem recover_deck (nd : x.bodyIds.Nodup) (m : z ∈ x.cuts d)
    (s : Follow g z row) (shape : CutShape row z ids)
    (hit : ∀ j, row (cutFields j) = optPtr (z.hitSites j)) :
    let h := GraphRows.body x g
    h.lookup z.left.cache = some (cutPointRow z.left.point) ∧
    h.lookup z.right.cache = some (cutPointRow z.right.point) ∧
    h.lookup z.addr = some (cutRow z (IndexedHull.prior ids z.addr)
      (IndexedHull.afterWord ids z.addr)) := by
  have distinct := (List.nodup_flatMap.mp (deck_unique nd)).1 z (Cut.both m)
  simp [Cut.ids] at distinct
  have read {i : ℕ} {r : TieBookWrapper.Row} (mi : i ∈ z.ids) (lk : g.lookup i = some r) :
      (GraphRows.body x g).lookup i = some (rewind x i r) := by
    obtain ⟨off,_,_,key⟩ := cut_ne_lane nd m mi
    rw [GraphRows.body,mapped_read _ key lk,GraphRows.stripped,ite_eq_right off]
  have copy {i : ℕ} {r : TieBookWrapper.Row} (mi : i ∈ z.ids) (diff : z.addr ≠ i)
      (lk : g.lookup i = some r) : (GraphRows.body x g).lookup i = some r := by
    rw [read mi lk]
    congr 1
    funext j
    rw [rewind,deck_port nd m mi,ite_eq_right (fun h => diff h.1.symm)]
  obtain ⟨l,lk,low⟩ := s.head
  refine ⟨copy (by simp [Cut.ids]) distinct.1.1 s.left,
    copy (by simp [Cut.ids]) distinct.1.2 s.right,?_⟩
  rw [read List.mem_cons_self lk]
  apply congrArg some
  funext j
  rw [rewind,deck_port nd m List.mem_cons_self]
  obtain ⟨A,B,C,D⟩ := shape
  have h₀ : row 3 = optPtr (z.hitSites 0) := hit 0
  have h₁ : row 4 = optPtr (z.hitSites 1) := hit 1
  have h₂ : row 5 = optPtr (z.hitSites 2) := hit 2
  have h₃ : row 6 = optPtr (z.hitSites 3) := hit 3
  fin_cases j <;> simp +decide [cutRow,low,A,B,C,D,h₀,h₁,h₂,h₃]

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
